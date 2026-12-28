module
public import NegativeEdge
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula

variable {p t : ℝ}

theorem saturation (A : Certificate r n p) (b : Double r n) :
    A.Y b*A.Z b = -(entry A.X b* |A.Y b|) := by
  have h (c) (_ : c ∈ univ) : 0 ≤ A.Y c*A.Z c + entry A.X c* |A.Y c| := by
    have hb := mul_le_mul_of_nonneg_left (A.bounded c) (abs_nonneg (A.Y c))
    rw [← abs_mul] at hb
    linarith [neg_le_abs (A.Y c*A.Z c)]
  have he := single_le_sum h (mem_univ b)
  rw [sum_add_distrib,A.perturbs,show (∑ c,entry A.X c* |A.Y c|) = (n:ℝ)^2 from A.norm] at he
  linarith [h b (mem_univ b)]

def netRow (X : Table r n) (v : Costs r n) (i : Fin r) (a : Fin n) :=
  ∑ j,∑ b,X.val i a j b*edgeCost v i a j b

theorem movedRow (A : Certificate r n p) (ht : t ∈ Set.Icc (0:ℝ) 1) (i a) :
    (1+t)*netRow (moveTable A ht) A.Y i a = netRow A.X A.Y i a-t*loadRow A.X A.Y i a := by
  unfold netRow loadRow
  simp only [mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => sum_congr rfl fun b _ => ?_
  by_cases h : i = j
  · subst j;simp [risk,edgeCost]
  have he := saturation A (indexOfEdge i a j b h)
  rw [entryIndex] at he
  simp only [risk,edgeCost,moveTable,dite_eq_left h,moved,entryIndex]
  have hp : 0 < 1+t := by linarith [ht.1]
  field_simp
  linear_combination t*he

theorem priceSupport (A : Certificate r n p) :
    ∃ u : Transfer.Mass r n,(∀ x,0 ≤ u x) ∧
      (∀ i a j b,i ≠ j → Transfer.pair u i a j b = A.X.val i a j b) ∧
      ∀ x,u x*wordPrice A.Y x = 0 := by
  obtain ⟨u,hu,he⟩ := A.repr
  have hs : ∑ x,u x*wordPrice A.Y x = 0 := by
    simp only [wordPrice,mul_sum]
    rw [sum_comm,← A.contact]
    refine sum_congr rfl fun b _ => ?_
    unfold entry
    rw [← he _ _ _ _ b.1.property.ne,mul_sum]
    exact sum_congr rfl fun x _ => by simp [incidence,mul_ite,mul_comm]
  exact ⟨u,hu,he,fun x => le_antisymm
    ((single_le_sum (s := univ) (f := fun a => u a*wordPrice A.Y a)
      (fun a _ => mul_nonneg (hu a) (A.valid a)) (mem_univ x)).trans_eq hs)
    (mul_nonneg (hu x) (A.valid x))⟩

theorem zeroThrough (A : Certificate r n p) (i a j b) (h : i ≠ j) :
    ∃ x : Word r n,x i = a ∧ x j = b ∧ wordPrice A.Y x = 0 := by
  obtain ⟨u,_,he,hs⟩ := priceSupport A
  by_contra! hn
  have hh : Transfer.pair u i a j b = 0 := by
    apply sum_eq_zero
    intro x _
    split
    next hx => exact (mul_eq_zero.mp (hs x)).resolve_right (hn x hx.1 hx.2)
    rfl
  rw [he i a j b h] at hh
  exact (A.pos i a j b).ne' hh

end Formula
end
end
end Multipartite
