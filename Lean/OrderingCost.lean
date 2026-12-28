module
public import PrefixCost
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula

variable {ι : Type} [DecidableEq ι]

def leftCost (S : Finset ι) (s : ℝ) (Q : ι → ℝ → ℝ) :=
  (∑ j ∈ S,(Q j s-Q j (s-S.card)))/(S.card:ℝ)

theorem orderStep {S : Finset ι} (hs : S.Nonempty) (s : ℝ) (Q : ι → ℝ → ℝ) :
    ∃ i ∈ S,Q i (s-S.card+1)-Q i (s-S.card) + leftCost (S.erase i) s Q ≤ leftCost S s Q := by
  let k := s-S.card
  let F := fun j => Q j s-Q j (k+1)
  let G := fun j => Q j (k+1)-Q j k
  have hp : 0 < S.card := card_pos.mpr hs
  have hp' : 0 < (S.card:ℝ) := by exact_mod_cast hp
  by_cases h : S.card = 1
  · obtain ⟨i,rfl⟩ := card_eq_one.mp h
    exact ⟨i,mem_singleton_self _,by simp [leftCost]⟩
  have hn : 0 < (S.card:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < S.card by omega))
  have hf (i) (hi : i ∈ S) :
      leftCost (S.erase i) s Q = ((∑ j ∈ S,F j)-F i)/((S.card:ℝ)-1) := by
    unfold leftCost
    rw [card_erase_of_mem hi,Nat.cast_sub hp,Nat.cast_one,show s-((S.card:ℝ)-1) = k+1 by unfold k;ring]
    rw [← sum_erase_eq_sub hi]
  have he : ∑ i ∈ S,leftCost (S.erase i) s Q = ∑ i ∈ S,F i := by
    rw [sum_congr rfl hf]
    simp only [div_eq_mul_inv,← sum_mul,sum_sub_distrib,sum_const,nsmul_eq_mul]
    field_simp
  have hb : ∑ i ∈ S,(G i+leftCost (S.erase i) s Q) = ∑ _i ∈ S,leftCost S s Q := by
    rw [sum_add_distrib,he,← sum_add_distrib,sum_const,nsmul_eq_mul,leftCost,mul_div_cancel₀ _ hp'.ne']
    exact sum_congr rfl fun i _ => by unfold G F k;ring
  by_contra! hu
  exact hb.not_gt (sum_lt_sum_of_nonempty hs hu)

omit [DecidableEq ι] in
theorem orderStart {S : Finset ι} {α : Type} [Fintype α] [Nonempty α]
    (w f : ι → α → ℝ) (hw : ∀ i x,0 ≤ w i x) (hm : ∀ i ∈ S,∑ x,w i x = (S.card:ℝ)) :
    leftCost S S.card (fun i => prefixCost (w i) (f i)) ≤
      (∑ i ∈ S,∑ x,w i x*f i x)/(S.card:ℝ) := by
  unfold leftCost
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro i hi
  rw [sub_self,← hm i hi]
  exact (sub_le_self _ (prefixStart (hw i) (f i))).trans (prefixTotal (hw i) (f i))

end Formula
end
end
end Multipartite
