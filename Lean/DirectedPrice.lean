module
public import CheapWord
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula

def edgeCost (v : Costs r n) (i : Fin r) (a : Fin n) (j : Fin r) (b : Fin n) :=
  if h : i ≠ j then v (indexOfEdge i a j b h) else 0

theorem edgeSwap (v : Costs r n) (i a j b) : edgeCost v i a j b = edgeCost v j b i a := by
  by_cases h : i = j
  · subst i;simp [edgeCost]
  simp only [edgeCost,dite_eq_left h,dite_eq_left (Ne.symm h),indexSwap i a j b h]

theorem directedSum (v : Costs r n) (x : Word r n) :
    ∑ i,∑ j,edgeCost v i (x i) j (x j) = 2*wordPrice v x := by
  let F := fun (i j : Fin r) => if i < j then edgeCost v i (x i) j (x j) else 0
  have hh (i j) : edgeCost v i (x i) j (x j) = F i j + F j i := by
    rcases lt_trichotomy i j with h|h|h
    · simp [F,h,h.not_gt]
    · subst j;simp [F,edgeCost]
    · simp [F,h,h.not_gt,edgeSwap v i (x i) j (x j)]
  have he : wordPrice v x = ∑ i,∑ j,F i j := by
    have h : wordPrice v x = ∑ p : Pair r,edgeCost v p.val.1 (x p.val.1) p.val.2 (x p.val.2) := by
      simp only [wordPrice,Fintype.sum_prod_type]
      refine sum_congr rfl fun p _ => ?_
      rcases p with ⟨⟨i,j⟩,h⟩
      change i < j at h
      simp [incidence,edgeCost,h.ne,indexOfEdge,h,mul_ite,ite_and]
    rw [h,← Fintype.sum_prod_type' F]
    unfold F
    rw [← sum_filter]
    symm
    exact sum_subtype (p := fun p : Fin r × Fin r => p.1 < p.2) (univ.filter fun p : Fin r × Fin r => p.1 < p.2)
      (by simp) (fun p => edgeCost v p.1 (x p.1) p.2 (x p.2))
  simp_rw [hh,sum_add_distrib]
  rw [he,two_mul,sum_comm (f := fun i j => F j i)]

def piece (v : Costs r n) (S : Finset (Fin r)) (x : Word r n) :=
  ∑ i ∈ S,∑ j ∈ S,edgeCost v i (x i) j (x j)

theorem pieceErase (v : Costs r n) (S : Finset (Fin r)) (x : Word r n)
    (i : Fin r) (hi : i ∈ S) : piece v S x =
    2*(∑ j ∈ S.erase i,edgeCost v i (x i) j (x j)) + piece v (S.erase i) x := by
  have hs (j) : ∑ k ∈ S,edgeCost v j (x j) k (x k) =
      edgeCost v i (x i) j (x j) + ∑ k ∈ S.erase i,edgeCost v j (x j) k (x k) := by
    rw [← add_sum_erase _ _ hi,edgeSwap v j (x j) i (x i)]
  unfold piece
  rw [← add_sum_erase _ _ hi,hs i,show edgeCost v i (x i) i (x i) = 0 by simp [edgeCost],
    sum_congr rfl (fun j _ => hs j),sum_add_distrib]
  ring

theorem pieceUpdate (v : Costs r n) (S : Finset (Fin r)) (x : Word r n)
    (i : Fin r) (hi : i ∉ S) (a : Fin n) :
    piece v S (Function.update x i a) = piece v S x := by
  refine sum_congr rfl fun j hj => sum_congr rfl fun k hk => ?_
  rw [Function.update_of_ne (show j ≠ i by grind),Function.update_of_ne (show k ≠ i by grind)]

end Formula
end
end
end Multipartite
