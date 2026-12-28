module
public import Strata
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Sample
open Correction

variable {T B : Table r m} {d : Rows r m} {η : ℝ}

theorem equalize (hr : 3 ≤ r) (hm : 0 < m) (hη : 0 ≤ η)
    (h : ∀ i x j, i ≠ j → |d i x-avg T i x j| ≤ η) :
    ∃ D : Rows r m,(∀ i x,d i x ≤ D i x) ∧ (∀ i j,mean (D i) = mean (D j)) ∧
      (∀ i x j,i ≠ j → |D i x-avg T i x j| ≤ 3*η) := by
  have err (i j : Fin r) (hij : i ≠ j) :
      |mean (d i)-mean (fun x => avg T i x j)| ≤ η := by
    rw [← sub]
    exact (absMean _).trans ((mono fun x => h i x j hij).trans_eq (const hm η))
  have hh : (univ : Finset (Fin r)).Nonempty := ⟨⟨0,by omega⟩,mem_univ _⟩
  obtain ⟨k,_,hk⟩ := exists_max_image univ (fun i => mean (d i)) hh
  let u (i : Fin r) := mean (d k)-mean (d i)
  have hu (i) : 0 ≤ u i := sub_nonneg.mpr (hk i (mem_univ i))
  have hv (i) : u i ≤ 2*η := by
    by_cases e : k = i
    · unfold u;rw [e];linarith
    have h1 := (abs_le.mp (err k i e)).2
    rw [commute T k i] at h1
    unfold u
    linarith [(abs_le.mp (err i k (Ne.symm e))).1]
  refine ⟨fun i x => d i x + u i,fun i _ => le_add_of_nonneg_right (hu i),?_,?_⟩
  · intro i j
    rw [add,add,const hm,const hm]
    unfold u;ring
  · intro i x j hij
    obtain ⟨h1,h2⟩ := abs_le.mp (h i x j hij)
    exact abs_le.mpr ⟨by linarith [hu i],by linarith [hv i]⟩

theorem densePair (hm : 0 < m) (i j : Fin r) (hij : i ≠ j)
    (hB : ∀ i x j,i ≠ j → 2/3 ≤ avg B i x j)
    (he : ∀ i j,mean (d i) = mean (d j))
    (hd : ∀ i x j,i ≠ j → |d i x-avg T i x j| ≤ 3*η) :
    ∃ F : Mat m,(∀ x,mean (F x) = d i x-avg T i x j) ∧
      (∀ y,mean (fun x => F x y) = d j y-avg T j y i) ∧
      ∀ x y, |F x y| ≤ 51*η*B.val i x j y := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  let M : Mat m := fun x y => B.val i x j y
  have hb : Dense M := by
    refine ⟨fun x y => B.bounds i x j y,?_,?_⟩
    · intro x
      have hh := (le_div_iff₀ hp).mp (hB i x j hij)
      unfold row M;linarith
    · intro y
      have hh := (le_div_iff₀ hp).mp (hB j y i hij.symm)
      unfold col M
      simp_rw [B.symm i _ j y]
      linarith
  let err (a b : Fin r) (x : Fin m) := (m:ℝ)*(d a x-avg T a x b)
  have bd (a b : Fin r) (hab : a ≠ b) (x) : |err a b x| ≤ (m:ℝ)*(3*η) := by
    unfold err;rw [abs_mul,abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left (hd a x b hab) hp.le
  have ht : ∑ x,err i j x = ∑ x,err j i x := by
    apply (div_left_inj₀ hp.ne').mp
    change mean (err i j) = mean (err j i)
    unfold err;rw [scale,scale,sub,sub,he i j,commute T i j]
  obtain ⟨hl,hr,hb'⟩ := repair hb hm ht (bd i j hij) (bd j i hij.symm)
  let F := fixMatrix M (err i j) (err j i)
  refine ⟨F,?_,?_,?_⟩
  · intro x
    change row F x / (m:ℝ) = _
    rw [show row F = err i j from hl];unfold err;field_simp
  · intro y
    change col F y / (m:ℝ) = _
    rw [show col F = err j i from hr];unfold err;field_simp
  · intro x y
    refine (hb' x y).trans_eq ?_
    unfold M;field_simp;ring

theorem denseRestore (hr : 3 ≤ r) (hm : 0 < m) (hη : 0 ≤ η)
    (h : ∀ i x j, i ≠ j → |d i x-avg T i x j| ≤ η)
    (hB : ∀ i x j,i ≠ j → 2/3 ≤ avg B i x j)
    (hroom : ∀ i x j y,i ≠ j →
      51*η*B.val i x j y ≤ T.val i x j y ∧ T.val i x j y ≤ 1-51*η*B.val i x j y) :
    ∃ U : Table r m, Regular U ∧ (∀ i x j,i ≠ j → d i x ≤ avg U i x j) ∧
      ∀ i x j y,i ≠ j → |U.val i x j y - T.val i x j y| ≤ 51*η*B.val i x j y := by
  obtain ⟨D,h1,h2,h3⟩ := equalize hr hm hη h
  have ex (i j : Fin r) : ∃ F : Mat m, i ≠ j →
      (∀ x,mean (F x) = D i x-avg T i x j) ∧
      (∀ y,mean (fun x => F x y) = D j y-avg T j y i) ∧
      ∀ x y, |F x y| ≤ 51*η*B.val i x j y := by
    by_cases he : i = j
    · exact ⟨0,fun hh => (hh he).elim⟩
    obtain ⟨F,hf⟩ := densePair hm i j he hB h2 h3
    exact ⟨F,fun _ => hf⟩
  choose F hf using ex
  let g (i : Fin r) (x : Fin m) (j : Fin r) (y : Fin m) :=
    if i < j then F i j x y else F j i y x
  have gb (i x j y) (hij : i ≠ j) : |g i x j y| ≤ 51*η*B.val i x j y := by
    unfold g
    split
    · exact (hf i j hij).2.2 x y
    · rw [B.symm];exact (hf j i hij.symm).2.2 y x
  let U : Table r m := {
    val := fun i x j y => if i = j then 0 else T.val i x j y + g i x j y
    symm := by
      intro i x j y
      rcases lt_trichotomy i j with hij|hij|hij
      · simp [g,hij,hij.ne,hij.ne',not_lt.mpr hij.le,T.symm i x j y]
      · simp [hij]
      · simp [g,hij,hij.ne,hij.ne',not_lt.mpr hij.le,T.symm i x j y]
    bounds := by
      intro i x j y
      split
      · simp
      next hij =>
        have hb := abs_le.mp (gb i x j y hij)
        have hv := hroom i x j y hij
        constructor <;> linarith }
  have rows (i x j) (hij : i ≠ j) : avg U i x j = D i x := by
    change mean (U.val i x j) = _
    simp only [U,ite_eq_right hij]
    rw [add]
    have ge : mean (g i x j) = D i x-avg T i x j := by
      by_cases ht : i < j
      · simpa [g,ht] using (hf i j hij).1 x
      · simpa [g,ht] using (hf j i hij.symm).2.1 x
    rw [ge]
    change avg T i x j + _ = _
    ring
  refine ⟨U,fun i x j k hij hik => (rows i x j hij).trans (rows i x k hik).symm,
    fun i x j hij => (h1 i x).trans (rows i x j hij).ge,?_⟩
  intro i x j y hij
  simp only [U,ite_eq_right hij,add_sub_cancel_left]
  exact gb i x j y hij

theorem denseOutcome (hr : 3 ≤ r) (hm : 0 < m) (hη : 0 ≤ η)
    (h : ∀ i x j, i ≠ j → |d i x-avg T i x j| ≤ η)
    (hB : ∀ i x j,i ≠ j → 2/3 ≤ avg B i x j)
    (hroom : ∀ i x j y,i ≠ j →
      51*η*B.val i x j y ≤ T.val i x j y ∧ T.val i x j y ≤ 1-51*η*B.val i x j y)
    {p : ℝ} (hp : W r m < p) (hp' : p ≤ 1) (hd : ∀ i x,p ≤ d i x) :
    ∃ U : Table r m, Representable U ∧
      ∀ i x j y,i ≠ j → |U.val i x j y - T.val i x j y| ≤ 51*η*B.val i x j y := by
  obtain ⟨U,hu,h1,h2⟩ := denseRestore hr hm hη h hB hroom
  refine ⟨U,?_,h2⟩
  by_contra hbad
  have hw : p ∈ values r m := Or.inr ⟨⟨(W_bounds r m).1.trans hp.le,hp'⟩,
    U,hu,fun i x j hij => (hd i x).trans (h1 i x j hij),hbad⟩
  exact hp.not_ge (le_csSup (show BddAbove (values r m) from ⟨1,valuesBound _ _⟩) hw)

end Sample
end
end
end Multipartite
