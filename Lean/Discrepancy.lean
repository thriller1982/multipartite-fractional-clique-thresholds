module
public import PairSigns
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Signs
open Transfer Real

theorem dScale {K : ℝ} (hr : 0 < r) (hn : 0 < n)
    (h : 2560*root (288/(r:ℝ)) ≤ K) :
    2560*root ((n:ℝ)*((r:ℝ)*(2*n))*(12*n/(r:ℝ))^2)/(2*n:ℝ) ≤ K/√(2*n:ℝ) := by
  have ht : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (r:ℝ) := by exact_mod_cast hr
  have he : (n:ℝ)*((r:ℝ)*(2*n))*(12*n/(r:ℝ))^2 = (288/(r:ℝ))*((n:ℝ)^4) := by
    field_simp;ring
  have he' : root ((n:ℝ)^4) ≤ √(n:ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) (sqrt_nonneg _)
    rw [rootPow (by positivity),show 8 = 2*4 by decide,pow_mul,sq_sqrt ht.le]
  have h0 := rootNonneg (show 0 ≤ 288/(r:ℝ) by positivity)
  have hk : 0 ≤ K := (by positivity : 0 ≤ 2560 * root (288/(r:ℝ))).trans h
  rw [he,rootMul (by positivity) (by positivity),← mul_assoc]
  refine (div_le_div_of_nonneg_right (mul_le_mul h he' (rootNonneg (by positivity)) hk)
    (by positivity)).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hk
  exact (mul_le_mul_of_nonneg_right (sqrt_le_sqrt (by linarith : (n:ℝ) ≤ 2*n)) (sqrt_nonneg _)).trans_eq
    (mul_self_sqrt (by positivity))

theorem halves (hr : 3 ≤ r) {K : ℝ} (hk : 2560*root (288/(r:ℝ)) ≤ K) :
    Halves r K := by
  intro n hn X hX
  have hp : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hq : 0 < (n:ℝ) := by exact_mod_cast hn
  let I := Fin r × Fin (2*n)
  let f (j : Fin r) (v : I) (y : Fin (2*n)) :=
    if v.1 = j then (1:ℝ) else X.val v.1 v.2 j y
  have hf (j v y) : 0 ≤ f j v y ∧ f j v y ≤ 1 := by
    unfold f;split;norm_num;exact X.bounds _ _ _ _
  let V := 12*n/(r:ℝ)
  have hv : 0 < V := by unfold V;positivity
  have bound (j v) : ∑ x,diffRow (f j v) x ^ 2 ≤ V := by
    refine (diffBound (f j v) (hf j v)).2.trans ?_
    by_cases he : v.1 = j
    · simpa [f,he] using hv.le
    simp only [f,ite_eq_right he,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one,Nat.cast_mul,Nat.cast_ofNat]
    have h := (le_div_iff₀ (by positivity : 0 < ((2*n:ℕ):ℝ))).mp (hX v.1 v.2 j he)
    push_cast at h
    unfold V
    simp only [div_eq_mul_inv] at h ⊢
    linarith
  have hcard : n ≤ Fintype.card I := by
    simp only [I,Fintype.card_prod,Fintype.card_fin]
    exact le_trans (by omega : n ≤ 2*n) (Nat.le_mul_of_pos_left _ (by omega))
  choose s hs using fun j => signChoice hv n (Fin n) (Fintype.card_fin _) hcard
    (fun v => diffRow (f j v)) (fun v => (diffBound _ (hf j v)).1) (bound j)
  refine ⟨fun j => splitBy (s j),?_⟩
  intro t i x j hij
  let v : I := (i,(splitBy (s i)).symm (t i,x))
  have he : f j v = X.val i v.2 j := by funext y;simp [f,v,hij]
  have h1 := splitError hn (f j v) (s j) (t j)
  have h2 := hs j v
  simp only [I,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat,V] at h2
  rw [he] at h1 h2
  have h3 := h1.le.trans ((div_le_div_of_nonneg_right h2 (by positivity)).trans
    (dScale (by omega) hn hk))
  push_cast
  exact h3

theorem discrepancy : Discrepancy := by
  intro K hK
  obtain ⟨R,hR⟩ := exists_nat_gt (288/(K/2560)^8)
  filter_upwards [eventually_ge_atTop R,eventually_ge_atTop 3] with r h hr
  refine halves hr ?_
  rw [← le_div_iff₀' (by norm_num : (0:ℝ) < 2560)]
  apply le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) (by positivity)
  rw [rootPow (by positivity),div_le_iff₀ (by positivity)]
  exact ((div_lt_iff₀' (by positivity)).mp (hR.trans_le (by exact_mod_cast h : (R:ℝ) ≤ r))).le

theorem growing : GrowingParts := growingOfDiscrepancy discrepancy
theorem twoRemaining (hs : Sample.Stratified) (hc : Formula.Comparisons) :
    MainResult := combine hs discrepancy hc

end Signs
end
end
end Multipartite
