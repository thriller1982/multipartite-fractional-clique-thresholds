module
public import RowTest
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula

variable {p t : ℝ}

def moved (A : Certificate r n p) (_ht : t ∈ Set.Icc (0:ℝ) 1) (b : Double r n) :=
  (entry A.X b + t*A.Z b)/(1+t)

theorem movedBounds (A : Certificate r n p) (ht : t ∈ Set.Icc (0:ℝ) 1) (b : Double r n) :
    0 ≤ moved A ht b ∧ moved A ht b ≤ 1 ∧ entry A.X b-2*t ≤ moved A ht b := by
  have h0 : 0 ≤ entry A.X b := (A.X.bounds _ _ _ _).1
  have h1 : entry A.X b ≤ 1 := (A.X.bounds _ _ _ _).2
  have h := abs_le.mp (A.bounded b)
  have hl := mul_le_mul_of_nonneg_left h.1 ht.1
  have hu := mul_le_mul_of_nonneg_left h.2 ht.1
  have hp : 0 < 1+t := by linarith [ht.1]
  have hs := mul_le_mul_of_nonneg_right ht.2 h0
  have hk := mul_le_mul_of_nonneg_left h1 ht.1
  unfold moved
  refine ⟨div_nonneg (by linarith) hp.le,(div_le_one hp).mpr (by linarith),
    (le_div_iff₀ hp).mpr (by nlinarith)⟩

def moveTable (A : Certificate r n p) (ht : t ∈ Set.Icc (0:ℝ) 1) : Table r n where
  val i x j y := if h : i ≠ j then moved A ht (indexOfEdge i x j y h) else 0
  symm i x j y := by
    by_cases h : i = j
    · subst i;simp
    simp only [dite_eq_left h,dite_eq_left (Ne.symm h),indexSwap i x j y h]
  bounds i x j y := by
    split
    · exact ⟨(movedBounds _ _ _).1,(movedBounds _ _ _).2.1⟩
    norm_num

theorem moveRegular (A : Certificate r n p) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Regular (moveTable A ht) := by
  intro i x j k h g
  have he := A.regular i x j k h g
  by_cases hn : n = 0
  · exact Fin.elim0 (hn ▸ x)
  have hs := (div_left_inj₀ (show (n:ℝ) ≠ 0 by exact_mod_cast hn)).mp he
  simp only [avg,moveTable,dite_eq_left h,dite_eq_left g,moved,entryIndex,div_eq_mul_inv,← sum_mul,
    sum_add_distrib,← mul_sum,hs,balancedDirection A i x j k h g]

theorem moveFloor (hn : 0 < n) (A : Certificate r n p) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (i x j) (h : i ≠ j) : p-2*t ≤ avg (moveTable A ht) i x j := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hf := (le_div_iff₀ hn').mp (A.floor i x j h)
  apply (le_div_iff₀ hn').mpr
  refine le_trans ?_ (sum_le_sum (s := univ) fun y _ =>
    (movedBounds A ht (indexOfEdge i x j y h)).2.2 |>.trans_eq (by simp [moveTable,h]))
  simp only [entryIndex,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith

theorem moveContact (A : Certificate r n p) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∑ b,A.Y b*entry (moveTable A ht) b = -t/(1+t)*(n:ℝ)^2 := by
  have he (b : Double r n) : entry (moveTable A ht) b = moved A ht b := by
    rcases b with ⟨⟨⟨i,j⟩,h⟩,x,y⟩
    change i < j at h
    simp [entry,moveTable,h.ne,indexOfEdge,h]
  have hh (b) : A.Y b*entry (moveTable A ht) b =
      (A.Y b*entry A.X b + t*(A.Y b*A.Z b))*(1+t)⁻¹ := by rw [he,moved];ring
  simp_rw [hh]
  rw [← sum_mul,sum_add_distrib,← mul_sum,A.contact,A.perturbs]
  ring

end Formula
end
end
end Multipartite
