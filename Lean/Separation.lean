module
public import Shrink
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Sample
open Formula

abbrev Price (r m : ℕ) := Pair r → Fin m → Fin m → ℝ

def feasible (Y : Price r m) := ∀ t : Word r m,
  0 ≤ ∑ p,Y p (t p.val.1) (t p.val.2)

def value (Y : Price r m) (T : Table r m) :=
  ∑ p, mean fun x => mean fun y => Y p x y * T.val p.val.1 x p.val.2 y

theorem dualNonneg {Y : Price r m} {T : Table r m} (hy : feasible Y) (ht : Representable T) :
    0 ≤ value Y T := by
  obtain ⟨w,hw,he⟩ := ht
  have eq (p : Pair r) := evaluatePair T w p.val.1 p.val.2
    (fun x y => he p.val.1 x p.val.2 y (ne_of_lt p.property)) (Y p)
  unfold value mean
  simp only [div_eq_mul_inv,← sum_mul,← eq]
  rw [sum_comm]
  apply mul_nonneg _ (by positivity)
  apply mul_nonneg _ (by positivity)
  apply sum_nonneg
  intro t _
  rw [← sum_mul]
  exact mul_nonneg (hy t) (hw t)

theorem valueChange {Y : Price r m} {T U : Table r m} {C δ : ℝ}
    (hc : 0 ≤ C) (hy : ∀ p x y,|Y p x y| ≤ C)
    (h : ∀ i j,i ≠ j → mean (fun x => mean (fun y => |U.val i x j y-T.val i x j y|)) ≤ δ) :
    value Y U ≤ value Y T + Fintype.card (Pair r)*(C*δ) := by
  rw [← sub_le_iff_le_add']
  unfold value
  rw [← sum_sub_distrib]
  have eq : (Fintype.card (Pair r):ℝ)*(C*δ) = ∑ _ : Pair r,C*δ := by simp
  rw [eq]
  apply sum_le_sum
  intro p _
  let i := p.val.1
  let j := p.val.2
  have h1 (x y) : Y p x y*U.val i x j y-Y p x y*T.val i x j y ≤
      C*|U.val i x j y-T.val i x j y| := by
    rw [← mul_sub]
    exact (le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_mul_of_nonneg_right (hy p x y) (abs_nonneg _)))
  simp_rw [← sub]
  refine (mono fun x => mono (h1 x)).trans ?_
  simp_rw [scale]
  exact mul_le_mul_of_nonneg_left (h i j (ne_of_lt p.property)) hc

theorem repairCertificate {T : Table r m} {Y : Price r m} {a b C c p : ℝ}
    {d e : Rows r m} (hr : 3 ≤ r) (hm : 0 < m)
    (ha : 0 < a) (hc : 20*a ≤ c) (hc' : c ≤ 1-20*a)
    (hb : 0 ≤ b) (hpc : p ≤ c) (hd : ∀ i x,p ≤ d i x)
    (he : ∀ i x,0 ≤ e i x) (hem : ∀ i,mean (e i) ≤ a*a*b)
    (herr : ∀ i x j,i ≠ j → |d i x-avg T i x j| ≤ e i x)
    (hC : 0 ≤ C) (hy : ∀ q x y,|Y q x y| ≤ C) (hf : feasible Y)
    (hneg : value Y T + Fintype.card (Pair r)*(C*(8*b)) < 0) :
    p ≤ W r m := by
  by_cases hp : p ≤ 0
  · exact hp.trans (W_bounds r m).1
  obtain ⟨U,hu,h1,h2⟩ := meanRepair hr hm ha hc hc' hb hpc hd he hem herr
  have bad : ¬ Representable U := fun h =>
    (not_lt_of_ge (dualNonneg hf h)) ((valueChange hC hy h2).trans_lt hneg)
  exact le_csSup (show BddAbove (values r m) from ⟨1,valuesBound _ _⟩)
    (Or.inr ⟨⟨by linarith,by linarith⟩,U,hu,h1,bad⟩)

end Sample
end
end
end Multipartite
