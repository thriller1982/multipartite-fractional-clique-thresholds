module
public import LinkChoice
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula

theorem twoPinned (v : Costs r n) (hv : ∀ x,0 ≤ wordPrice v x) (i a j b) (h : i ≠ j)
    (x : Word r n) (S : Finset (Fin r)) (hs : S = (univ.erase i).erase j) :
    0 ≤ 2*edgeCost v i a j b +
      (∑ k ∈ S,(2*edgeCost v i a k (x k)+2*edgeCost v j b k (x k))) + piece v S x := by
  subst S
  have hj := mem_erase.mpr ⟨h.symm,mem_univ j⟩
  let y := Function.update x j b
  let z := Function.update y i a
  have hh : 0 ≤ piece v univ z := by
    rw [piece,directedSum]
    exact mul_nonneg (by norm_num) (hv z)
  rw [pieceErase _ _ _ i (mem_univ i),← add_sum_erase _ _ hj] at hh
  have hkeep (k) (hk : k ∈ (univ.erase i).erase j) : z k = x k := by
    simp only [z,y,Function.update_of_ne (mem_erase.mp (mem_erase.mp hk).2).1,
      Function.update_of_ne (mem_erase.mp hk).1]
  have hz : z i = a := Function.update_self _ _ _
  have hz' : z j = b := by simp [z,y,h.symm]
  rw [hz,hz',sum_congr rfl (fun k hk => congrArg (edgeCost v i a k) (hkeep k hk))] at hh
  unfold z at hh
  rw [pieceUpdate _ _ _ _ (notMem_erase _ _) _,pieceErase _ _ _ j hj] at hh
  unfold y at hh
  rw [pieceUpdate _ _ _ _ (notMem_erase _ _) _,Function.update_self,
    sum_congr rfl (fun k hk => congrArg (edgeCost v j b k)
      (Function.update_of_ne (mem_erase.mp hk).1 b x))] at hh
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  linarith

theorem tollLoad (S : Finset (Fin r)) (X : Table r n) (v : Costs r n)
    {e W : ℝ} (he : 0 < e) (hw : 0 ≤ W) (i a) :
    ∑ j ∈ S,∑ b,W*(2*toll X v e i a j b) ≤ W*(2/e)*loadRow X v i a := by
  unfold loadRow
  simp only [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun j _ _ => sum_nonneg fun b _ => mul_nonneg (by positivity) (riskPos X v i a j b)))
  exact sum_le_sum fun j _ => sum_le_sum fun b _ => by unfold toll;exact le_of_eq (by ring)

end Formula
end
end
end Multipartite
