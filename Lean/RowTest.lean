module
public import NormalizedBoundary
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula

def indexOfEdge (i : Fin r) (x : Fin n) (j : Fin r) (y : Fin n) (h : i ≠ j) : Double r n :=
  if g : i < j then (⟨(i,j),g⟩,x,y) else (⟨(j,i),lt_of_le_of_ne (le_of_not_gt g) h.symm⟩,y,x)

theorem entryIndex (T : Table r n) (i x j y) (h : i ≠ j) :
    entry T (indexOfEdge i x j y h) = T.val i x j y := by
  unfold indexOfEdge
  split
  · rfl
  · exact T.symm j y i x

theorem indexSwap (i : Fin r) (x : Fin n) (j : Fin r) (y : Fin n) (h : i ≠ j) :
    indexOfEdge i x j y h = indexOfEdge j y i x h.symm := by
  rcases lt_or_gt_of_ne h with g|g
  · simp [indexOfEdge,g,not_lt.mpr g.le]
  · simp [indexOfEdge,g,not_lt.mpr g.le]

def rowTest (i : Fin r) (x : Fin n) (j : Fin r) (h : i ≠ j) : Costs r n :=
  ∑ y : Fin n,Pi.single (indexOfEdge i x j y h) (1:ℝ)

theorem rowTestSum (i : Fin r) (x : Fin n) (j : Fin r) (h : i ≠ j) (v : Costs r n) :
    ∑ b,rowTest i x j h b*v b = ∑ y,v (indexOfEdge i x j y h) := by
  have he (b : Double r n) : rowTest i x j h b =
      ∑ y : Fin n,(Pi.single (indexOfEdge i x j y h) (1:ℝ) : Double r n → ℝ) b := by
    unfold rowTest
    exact Finset.sum_apply _ _ _
  simp only [he,sum_mul]
  rw [sum_comm]
  simp [Pi.single_apply,ite_mul]

theorem rowTestPrice (i : Fin r) (x : Fin n) (j : Fin r) (h : i ≠ j) (a : Word r n) :
    wordPrice (rowTest i x j h) a = if a i = x then 1 else 0 := by
  unfold wordPrice
  rw [rowTestSum]
  rcases lt_or_gt_of_ne h with g|g
  · simp [incidence,indexOfEdge,g,ite_and]
  · simp [incidence,indexOfEdge,not_lt.mpr g.le,ite_and]

theorem balancedDirection {p : ℝ} (A : Certificate r n p) (i x j k) (h : i ≠ j) (g : i ≠ k) :
    ∑ y,A.Z (indexOfEdge i x j y h) = ∑ y,A.Z (indexOfEdge i x k y g) := by
  have hz : wordPrice (rowTest i x j h-rowTest i x k g) = 0 := by
    change priceMap r n _ = 0
    rw [map_sub,sub_eq_zero]
    funext a
    exact (rowTestPrice i x j h a).trans (rowTestPrice i x k g a).symm
  have hv := A.annihilates _ hz
  simp only [Pi.sub_apply,sub_mul,sum_sub_distrib,rowTestSum,sub_eq_zero] at hv
  exact hv

end Formula
end
end
end Multipartite
