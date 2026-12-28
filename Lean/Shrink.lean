module
public import Mean
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Sample
variable {T : Table r m} {d e : Rows r m} {c b a p : ℝ}

def keep (a v : ℝ) := max 0 (1-v/a)

theorem keepBounds (ha : 0 < a) {v : ℝ} (hv : 0 ≤ v) :
    0 ≤ keep a v ∧ keep a v ≤ 1 ∧ keep a v * v ≤ a*(1-keep a v) ∧
    1-keep a v ≤ a⁻¹*v := by
  unfold keep
  by_cases h : v ≤ a
  · rw [max_eq_right (sub_nonneg.mpr ((div_le_one ha).mpr h))]
    have hx := div_nonneg hv ha.le
    have hy := (div_le_one ha).mpr h
    refine ⟨by linarith,by linarith,?_,?_⟩
    · rw [sub_sub_cancel,mul_div_cancel₀ _ ha.ne']
      nlinarith [mul_nonneg hx hv]
    · rw [sub_sub_cancel,div_eq_mul_inv,mul_comm]
  · have hx := (one_le_div ha).mpr (le_of_not_ge h)
    rw [max_eq_left (by linarith),inv_mul_eq_div]
    exact ⟨le_rfl,zero_le_one,by linarith,by linarith⟩

theorem shrink (hm : 0 < m) (ha : 0 < a) (hc : 20*a ≤ c) (hc' : c ≤ 1-20*a)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hpc : p ≤ c) (hd : ∀ i x,p ≤ d i x)
    (he : ∀ i x,0 ≤ e i x) (hem : ∀ i,mean (e i) ≤ a*a*b)
    (herr : ∀ i x j,i ≠ j → |d i x-avg T i x j| ≤ e i x) :
    ∃ (U : Table r m) (D β : Rows r m), Ready U D β b a ∧
    (∀ i x,p ≤ D i x) ∧ ∀ i j,
    mean (fun x => mean (fun y => |U.val i x j y-T.val i x j y|)) ≤ 4*b := by
  let s (i x) := keep a (e i x)
  let β (i x) := 1-(1-b)*s i x
  let D (i x) := c+(1-b)*s i x*(d i x-c)
  let w (i x j y) := (1-b)*s i x*s j y
  have hs (i x) : 0 ≤ s i x := (keepBounds ha (he i x)).1
  have hs' (i x) : s i x ≤ 1 := (keepBounds ha (he i x)).2.1
  have h0 : 0 ≤ 1-b := by linarith
  have hβ (i x) : b ≤ β i x := by
    unfold β;nlinarith [mul_le_mul_of_nonneg_left (hs' i x) h0]
  have hw (i x j y) : 0 ≤ w i x j y := mul_nonneg (mul_nonneg h0 (hs i x)) (hs j y)
  have room (i x j y) : max (β i x) (β j y) ≤ 1-w i x j y := by
    unfold β w
    apply max_le
    · exact sub_le_sub_left (mul_le_of_le_one_right (mul_nonneg h0 (hs i x)) (hs' j y)) _
    · rw [mul_right_comm]
      exact sub_le_sub_left (mul_le_of_le_one_right (mul_nonneg h0 (hs j y)) (hs' i x)) _
  have wr (i x j y) : 0 ≤ 1-w i x j y :=
    (hb.trans (hβ i x)).trans ((le_max_left _ _).trans (room i x j y))
  let u (i x j y) := c+w i x j y*(T.val i x j y-c)
  have hu (i x j y) :
      20*a*max (β i x) (β j y) ≤ u i x j y ∧
      u i x j y ≤ 1-20*a*max (β i x) (β j y) := by
    have h1 := mul_le_mul_of_nonneg_left (room i x j y) (show 0 ≤ 20*a by positivity)
    have h2 := mul_le_mul_of_nonneg_right hc (wr i x j y)
    have h3 := mul_le_mul_of_nonneg_right hc' (wr i x j y)
    have h4 := mul_nonneg (hw i x j y) (T.bounds i x j y).1
    have h5 := mul_le_mul_of_nonneg_left (T.bounds i x j y).2 (hw i x j y)
    unfold u
    constructor <;> linarith
  let U : Table r m := {
    val := u
    symm := by intro i x j y;unfold u w;rw [T.symm i x j y];ring
    bounds := by
      intro i x j y
      have h := hu i x j y
      have h1 := mul_nonneg (show 0 ≤ 20*a by positivity)
        ((hb.trans (hβ i x)).trans (le_max_left _ (β j y)))
      constructor <;> linarith }
  have loss (i) : mean (fun x => 1-s i x) ≤ a*b := by
    refine (mono fun x => (keepBounds ha (he i x)).2.2.2).trans ?_
    rw [scale]
    exact (mul_le_mul_of_nonneg_left (hem i) (inv_nonneg.mpr ha.le)).trans_eq (by field_simp)
  have cost (i) : mean (β i) ≤ 2*b := by
    have hi := loss i
    unfold β
    rw [sub,const hm,scale]
    rw [sub,const hm] at hi
    have hl : mean (s i) ≤ 1 := (mono (hs' i)).trans_eq (const hm 1)
    nlinarith
  have dist (i x j y) : |T.val i x j y-c| ≤ 1 := by
    have h := T.bounds i x j y
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  refine ⟨U,D,β,⟨ha.le,hb,hβ,cost,?_,fun i x j y _ => hu i x j y⟩,?_,?_⟩
  · intro i x j hij
    let g (y) := (1-s j y)*(T.val i x j y-c)
    have hg : |mean g| ≤ a*b := by
      refine (absMean _).trans ((mono ?_).trans (loss j))
      intro y
      unfold g
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (hs' j y))]
      exact mul_le_of_le_one_right (sub_nonneg.mpr (hs' j y)) (dist i x j y)
    have heq : D i x - avg U i x j =
        (1-b)*s i x*(d i x-avg T i x j + mean g) := by
      have eq (y) : U.val i x j y = c+(1-b)*s i x*((T.val i x j y-c)-g y) := by
        change u i x j y = _
        unfold u w g;ring
      change D i x - mean (U.val i x j) = _
      rw [show U.val i x j = _ from funext eq,add,scale,sub,sub,const hm]
      change D i x - (c+(1-b)*s i x*(avg T i x j-c-mean g)) = _
      unfold D;ring
    rw [heq,abs_mul,abs_of_nonneg (mul_nonneg h0 (hs i x))]
    refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
      (add_le_add (herr i x j hij) hg)) (mul_nonneg h0 (hs i x))).trans ?_
    have h1 : s i x*e i x ≤ a*(1-s i x) := (keepBounds ha (he i x)).2.2.1
    have h2 := mul_le_mul_of_nonneg_left h1 h0
    have h3 := mul_nonneg (hb.trans (hβ i x)) (mul_nonneg ha.le hb)
    unfold β at *
    linarith
  · intro i x
    have h1 := mul_le_mul_of_nonneg_left (hd i x) (mul_nonneg h0 (hs i x))
    have h2 := mul_le_mul_of_nonneg_left hpc (hb.trans (hβ i x))
    unfold β at h2
    unfold D
    linarith
  · intro i j
    have h (x y) : |U.val i x j y-T.val i x j y| ≤ β i x+β j y := by
      rw [show U.val i x j y-T.val i x j y = -(1-w i x j y)*(T.val i x j y-c) by
        change u i x j y-_ = _;unfold u;ring, abs_mul,abs_neg,abs_of_nonneg (wr i x j y)]
      refine (mul_le_of_le_one_right (wr i x j y) (dist i x j y)).trans ?_
      have hn := mul_nonneg h0 (mul_nonneg (sub_nonneg.mpr (hs' i x)) (sub_nonneg.mpr (hs' j y)))
      unfold β w;linarith
    refine (mono (fun x => mono (h x))).trans ?_
    simp_rw [add,const hm]
    linarith [cost i,cost j]

theorem meanRepair (hr : 3 ≤ r) (hm : 0 < m) (ha : 0 < a) (hc : 20*a ≤ c)
    (hc' : c ≤ 1-20*a) (hb : 0 ≤ b) (hpc : p ≤ c) (hd : ∀ i x,p ≤ d i x)
    (he : ∀ i x,0 ≤ e i x) (hem : ∀ i,mean (e i) ≤ a*a*b)
    (herr : ∀ i x j,i ≠ j → |d i x-avg T i x j| ≤ e i x) :
    ∃ U : Table r m, Regular U ∧ (∀ i x j,i ≠ j → p ≤ avg U i x j) ∧
      ∀ i j,i ≠ j → mean (fun x => mean (fun y => |U.val i x j y-T.val i x j y|)) ≤ 8*b := by
  rcases le_total b 1 with hl|hl
  · obtain ⟨V,D,β,hv,h1,h2⟩ := shrink hm ha hc hc' hb hl hpc hd he hem herr
    obtain ⟨U,hu,h3,h4⟩ := balance hv hr hm
    refine ⟨U,hu,fun i x j hij => (h1 i x).trans (h3 i x j hij),?_⟩
    intro i j hij
    refine (mono (fun x => mono (fun y => abs_sub_le (U.val i x j y)
      (V.val i x j y) (T.val i x j y)))).trans ?_
    simp_rw [add]
    linarith [h2 i j,h4 i j hij,mul_le_mul_of_nonneg_right hc hb,
      mul_le_mul_of_nonneg_right hc' hb]
  · let U : Table r m := {
      val := fun _ _ _ _ => c
      symm := by intros;rfl
      bounds := by intros;constructor <;> linarith }
    refine ⟨U,fun _ _ _ _ _ _ => rfl,?_,?_⟩
    · intro i x j _
      exact hpc.trans_eq (const hm c).symm
    · intro i j _
      have hh (x y) : |U.val i x j y-T.val i x j y| ≤ 1 := by
        change |c-_| ≤ 1
        have ht := T.bounds i x j y
        exact abs_le.mpr ⟨by linarith,by linarith⟩
      refine (mono (fun x => mono (hh x))).trans ?_
      simp_rw [const hm];linarith

end Sample
end
end
end Multipartite
