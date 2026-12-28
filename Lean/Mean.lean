module
public import Chain
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Sample

def mean (v : Fin m → ℝ) := (∑ i,v i)/(m:ℝ)

theorem mono {x y : Fin m → ℝ} (h : ∀ i,x i ≤ y i) : mean x ≤ mean y :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)

theorem const (hm : 0 < m) (a : ℝ) : mean (fun _ : Fin m => a) = a := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  simp [mean,mul_div_cancel_left₀ _ hp.ne']

theorem sub (x y : Fin m → ℝ) : mean (fun i => x i-y i) = mean x - mean y := by
  rw [mean,mean,mean,sum_sub_distrib,sub_div]

theorem add (x y : Fin m → ℝ) : mean (fun i => x i+y i) = mean x + mean y := by
  rw [mean,mean,mean,sum_add_distrib,add_div]

theorem scale (a : ℝ) (x : Fin m → ℝ) : mean (fun i => a*x i) = a*mean x := by
  rw [mean,mean,← mul_sum,mul_div_assoc]

theorem absMean (x : Fin m → ℝ) : |mean x| ≤ mean (fun i => |x i|) := by
  unfold mean
  rw [abs_div,abs_of_nonneg (show 0 ≤ (m:ℝ) by positivity)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)

theorem commute (T : Table r m) (i j : Fin r) :
    mean (fun x => avg T i x j) = mean (fun y => avg T j y i) := by
  unfold avg mean
  simp only [div_eq_mul_inv,← sum_mul]
  rw [sum_comm]
  congr 2
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => T.symm i x j y

abbrev Rows (r m : ℕ) := Fin r → Fin m → ℝ

structure Ready (T : Table r m) (d β : Rows r m) (b a : ℝ) : Prop where
  pos : 0 ≤ a
  base : 0 ≤ b
  floor : ∀ i x,b ≤ β i x
  cost : ∀ i,mean (β i) ≤ 2*b
  row : ∀ i x j,i ≠ j → |d i x-avg T i x j| ≤ a*β i x
  room : ∀ i x j y,i ≠ j →
    20*a*max (β i x) (β j y) ≤ T.val i x j y ∧
    T.val i x j y ≤ 1-20*a*max (β i x) (β j y)

variable {T : Table r m} {d β : Rows r m} {b a : ℝ}

theorem deviation (h : Ready T d β b a) (i j : Fin r) (hij : i ≠ j) :
    |mean (d i)-mean (fun x => avg T i x j)| ≤ 2*a*b := by
  rw [← sub]
  exact (absMean _).trans ((mono (fun x => h.row i x j hij)).trans (by
    rw [scale];nlinarith [mul_le_mul_of_nonneg_left (h.cost i) h.pos]))

theorem shift (h : Ready T d β b a) (hr : 3 ≤ r) (hm : 0 < m) :
    ∃ D : Rows r m,(∀ i x,d i x ≤ D i x) ∧ (∀ i j,mean (D i) = mean (D j)) ∧
      (∀ i x j,i ≠ j → |D i x-avg T i x j| ≤ 5*a*β i x) := by
  have hh : (univ : Finset (Fin r)).Nonempty := ⟨⟨0,by omega⟩,mem_univ _⟩
  obtain ⟨k,_,hk⟩ := exists_max_image univ (fun i => mean (d i)) hh
  let u (i : Fin r) := mean (d k)-mean (d i)
  have hu (i) : 0 ≤ u i := sub_nonneg.mpr (hk i (mem_univ i))
  have hv (i) : u i ≤ 4*a*b := by
    by_cases e : k = i
    · simp [u,e];exact mul_nonneg (mul_nonneg (by norm_num) h.pos) h.base
    have h1 := (abs_le.mp (deviation h k i e)).2
    rw [commute T k i] at h1
    unfold u
    linarith [(abs_le.mp (deviation h i k (Ne.symm e))).1]
  refine ⟨fun i x => d i x + u i,fun i _ => le_add_of_nonneg_right (hu i),?_,?_⟩
  · intro i j
    rw [add,add,const hm,const hm]
    unfold u;ring
  · intro i x j hij
    obtain ⟨h1,h2⟩ := abs_le.mp (h.row i x j hij)
    have h3 := mul_le_mul_of_nonneg_left (h.floor i x) h.pos
    have h4 := mul_nonneg h.pos h.base
    exact abs_le.mpr ⟨by linarith [hu i],by linarith [hv i]⟩

theorem balance (h : Ready T d β b a) (hr : 3 ≤ r) (hm : 0 < m) :
    ∃ U : Table r m, Regular U ∧ (∀ i x j,i ≠ j → d i x ≤ avg U i x j) ∧
      ∀ i j,i ≠ j → mean (fun x => mean (fun y => |U.val i x j y-T.val i x j y|)) ≤ 80*a*b := by
  obtain ⟨D,hD,he,he'⟩ := shift h hr hm
  let e (i j : Fin r) (x : Fin m) := D i x-avg T i x j
  have es (i j) : mean (e i j) = mean (e j i) := by
    unfold e
    rw [sub,sub,he i j,commute T i j]
  have eb (i j) (hij : i ≠ j) : |mean (e i j)| ≤ 10*a*b := by
    refine (absMean _).trans ((mono (fun x => he' i x j hij)).trans ?_)
    rw [scale]
    nlinarith [mul_le_mul_of_nonneg_left (h.cost i) h.pos]
  let f (i : Fin r) (x : Fin m) (j : Fin r) (y : Fin m) :=
    e i j x + e j i y - mean (e i j)
  have fb (i x j y) (hij : i ≠ j) : |f i x j y| ≤ 20*a*max (β i x) (β j y) := by
    have h1 := abs_le.mp (he' i x j hij)
    have h2 := abs_le.mp (he' j y i hij.symm)
    have h3 := abs_le.mp (eb i j hij)
    have h4 := mul_le_mul_of_nonneg_left (le_max_left (β i x) (β j y)) h.pos
    have h5 := mul_le_mul_of_nonneg_left (le_max_right (β i x) (β j y)) h.pos
    have h6 := mul_le_mul_of_nonneg_left (h.floor i x) h.pos
    change |D i x-avg T i x j+(D j y-avg T j y i)-mean (e i j)| ≤ _
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  let U : Table r m := {
    val := fun i x j y => if i = j then 0 else T.val i x j y + f i x j y
    symm := by
      intro i x j y
      by_cases hij : i = j
      · simp [hij]
      simp only [ite_eq_right hij,ite_eq_right (Ne.symm hij),f,T.symm i x j y,es i j]
      ring
    bounds := by
      intro i x j y
      split
      · simp
      next hij =>
        have h1 := abs_le.mp (fb i x j y hij)
        have h2 := h.room i x j y hij
        constructor <;> linarith }
  have rows (i x j) (hij : i ≠ j) : avg U i x j = D i x := by
    change mean (U.val i x j) = _
    simp only [U,ite_eq_right hij,f]
    rw [add,sub,add,const hm,const hm,es j i]
    change avg T i x j + (e i j x + _ - _) = _
    unfold e;ring
  refine ⟨U,fun i x j k hij hik => (rows i x j hij).trans (rows i x k hik).symm,
    fun i x j hij => (hD i x).trans (rows i x j hij).ge,?_⟩
  intro i j hij
  have cost (x y) : |U.val i x j y-T.val i x j y| ≤ 20*a*(β i x+β j y) := by
    simp only [U,ite_eq_right hij,add_sub_cancel_left]
    refine (fb i x j y hij).trans (mul_le_mul_of_nonneg_left ?_ (by linarith [h.pos]))
    exact max_le (le_add_of_nonneg_right (h.base.trans (h.floor j y)))
      (le_add_of_nonneg_left (h.base.trans (h.floor i x)))
  refine (mono (fun x => mono (cost x))).trans ?_
  simp_rw [scale,add,const hm]
  nlinarith [mul_le_mul_of_nonneg_left (h.cost i) h.pos,
    mul_le_mul_of_nonneg_left (h.cost j) h.pos]

end Sample
end
end
end Multipartite
