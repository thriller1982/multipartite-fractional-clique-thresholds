module
public import LowerLink
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula

open Transfer
variable {p : ℝ}

def anchoredMass (u : Mass r n) (i : Fin r) (a : Fin n) (x : Word r n) :=
  if x i = a then u x else 0

theorem anchoredSum {u : Mass r n} {X : Table r n}
    (hu : ∀ i a j b,i ≠ j → pair u i a j b = X.val i a j b)
    (i a j) (h : i ≠ j) (f : Fin n → ℝ) :
    ∑ x,anchoredMass u i a x*f (x j) = ∑ b,X.val i a j b*f b := by
  simp_rw [← hu i a j _ h]
  unfold pair
  simp only [sum_mul]
  rw [sum_comm (s := (univ : Finset (Fin n)))]
  exact sum_congr rfl fun x _ => by simp [anchoredMass,ite_mul,ite_and]

theorem conditionalBound (hr : 3 ≤ r) (hn : 0 < n) (A : Certificate r n p)
    {e : ℝ} (he : 0 < e) (he' : e < 1) (hL : (r:ℝ)*(1-p) ≤ 1-e)
    (i : Fin r) (a : Fin n) :
    2*netRow A.X A.Y i a ≤ n*((r:ℝ)^2*((r:ℝ)*(2/e)*r + (r:ℝ)^2*(r:ℝ)^2*(2/e))) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  obtain ⟨u,hu,hx,hs⟩ := priceSupport A
  let m := anchoredMass u i a
  let S := univ.erase i
  have hm (x) : 0 ≤ m x := by unfold m anchoredMass;split;exact hu _;exact le_rfl
  have mt : ∑ x,m x ≤ n := by
    let _ : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr (by omega)
    obtain ⟨j,hj⟩ := exists_ne i
    have h := anchoredSum hx i a j hj.symm (fun _ => 1)
    simp only [mul_one] at h
    refine h.le.trans ?_
    simpa using sum_le_sum (s := univ) fun b _ => (A.X.bounds i a j b).2
  have hl (j) (hj : j ∈ S) :
      ∑ x,m x*loadRow A.X A.Y j (x j) ≤ r*(n:ℝ)^2 := by
    unfold m
    rw [anchoredSum hx i a j (mem_erase.mp hj).1.symm (loadRow A.X A.Y j),← A.norm]
    exact (sum_le_sum fun b _ => mul_le_of_le_one_left (loadNonneg _ _ _ _)
      (A.X.bounds _ _ _ _).2).trans (loadSum _ _ _)
  let B := (r:ℝ)*(2/e)*r + (r:ℝ)^2*(r:ℝ)^2*(2/e)
  have hb : 0 ≤ B := by unfold B;positivity
  have hpair (j) (hj : j ∈ S) (k) (hk : k ∈ S) :
      ∑ x,m x*(-edgeCost A.Y j (x j) k (x k)) ≤ n*B := by
    by_cases h : j = k
    · subst k;simpa [edgeCost] using (show 0 ≤ (n:ℝ)*B by positivity)
    let L := ((r:ℝ)/n)*(2/e)
    let U := (r:ℝ)^2*((r:ℝ)^2*(2/e))
    have hq (x) : m x*(-edgeCost A.Y j (x j) k (x k)) ≤
        L/2*(m x*loadRow A.X A.Y j (x j))+L/2*(m x*loadRow A.X A.Y k (x k))+U*m x := by
      have hh := negativeEdge hr hn A.X A.Y A.valid he he' hL A.floor j (x j) k (x k) h
      rw [A.norm,show (r:ℝ)^2*((r/(n:ℝ))^2*(2/e)*(n:ℝ)^2) = U by unfold U;field_simp] at hh
      have h0 : 0 ≤ U := by unfold U;positivity
      change _ ≤ L*_ + U at hh
      linarith [mul_le_mul_of_nonneg_left hh (hm x),mul_nonneg h0 (hm x)]
    refine (sum_le_sum fun x _ => hq x).trans ?_
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum]
    have h0 : 0 ≤ L/2 := by unfold L;positivity
    have h1 : 0 ≤ U := by unfold U;positivity
    refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hl j hj) h0)
      (mul_le_mul_of_nonneg_left (hl k hk) h0)) (mul_le_mul_of_nonneg_left mt h1)).trans_eq ?_
    unfold L U B;field_simp;ring
  have heq (x) : 2*(∑ j ∈ S,m x*edgeCost A.Y i a j (x j)) =
      ∑ j ∈ S,∑ k ∈ S,m x*(-edgeCost A.Y j (x j) k (x k)) := by
    by_cases h : x i = a
    · subst a
      have h0 : m x*piece A.Y univ x = 0 := by
        rw [piece,directedSum]
        simp only [m,anchoredMass,ite_true]
        linarith [hs x]
      rw [pieceErase _ _ _ i (mem_univ _)] at h0
      change m x*(2*(∑ j ∈ S,edgeCost A.Y i (x i) j (x j))+piece A.Y S x) = 0 at h0
      simp only [← mul_sum,sum_neg_distrib]
      unfold piece at h0
      linarith
    simp [m,anchoredMass,h]
  have ha := sum_congr (s₁ := univ) rfl fun x _ => heq x
  rw [← mul_sum,sum_comm,sum_comm (t := S) (s := (univ : Finset (Word r n)))] at ha
  have hh : netRow A.X A.Y i a = ∑ j ∈ S,∑ x,m x*edgeCost A.Y i a j (x j) := by
    unfold netRow
    rw [← add_sum_erase _ _ (mem_univ i),sum_eq_zero (fun b _ => by simp [edgeCost]),zero_add]
    exact sum_congr rfl fun j hj =>
      (anchoredSum hx i a j (mem_erase.mp hj).1.symm (edgeCost A.Y i a j)).symm
  rw [hh,ha]
  have hcard : (S.card:ℝ) ≤ r := by exact_mod_cast (show S.card ≤ r by simp [S])
  refine le_trans (b := ∑ _j ∈ S,∑ _k ∈ S,(n:ℝ)*B) ?_ ?_
  · apply sum_le_sum
    intro j hj
    rw [sum_comm]
    exact sum_le_sum fun k hk => hpair j hj k hk
  simp only [sum_const,nsmul_eq_mul]
  change _ ≤ n*((r:ℝ)^2*B)
  convert mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hcard 2)
    (show 0 ≤ (n:ℝ)*B by positivity) using 1 <;> ring

end Formula
end
end
end Multipartite
