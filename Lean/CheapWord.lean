module
public import GreedyCost
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula

variable {ι α : Type} [DecidableEq ι] [DecidableEq α] [Fintype α] [Nonempty α]

theorem cheapWord (S : Finset ι) (B : ι → Finset α) (bad : ι → α → ι → Finset α)
    (w f g : ι → α → ℝ) (P : ι → α → ι → α → ℝ)
    {s D : ℝ} (hD : 0 ≤ D) (hw : ∀ i x,0 ≤ w i x) (hg : ∀ i x,0 ≤ g i x)
    (hp : ∀ i a j b,0 ≤ P i a j b) (hd : ∀ i a,P i a i a = 0)
    (hm : ∀ i ∈ S,∑ x,w i x = s)
    (hb : ∀ i ∈ S,∑ x ∈ B i,w i x ≤ s-S.card)
    (he : ∀ i ∈ S,∀ j ∈ S,i ≠ j → ∀ a,∑ b ∈ bad i a j,w j b ≤ 1)
    (hs : ∀ i ∈ S,∀ j ∈ S,i ≠ j → ∀ a b,a ∈ bad j b i → b ∈ bad i a j)
    (hu : ∀ i ∈ S,∀ j ∈ S,i ≠ j → ∑ a,w i a*(∑ b,w j b*charge P i a j b) ≤ D) :
    ∃ x,admissiblePick S B bad x ∧ jointCost S f g P x ≤
      leftCost S s (fun i => prefixCost (w i) (f i)) + spent S w g + (S.card:ℝ)^2*D := by
  induction S using Finset.strongInductionOn generalizing B g with
  | _ S ih =>
  rcases S.eq_empty_or_nonempty with rfl|hne
  · exact ⟨fun _ => Classical.arbitrary α,by simp [admissiblePick],by simp [jointCost,leftCost,spent]⟩
  let Q := fun i => prefixCost (w i) (f i)
  obtain ⟨i,hi,hi'⟩ := orderStep hne s Q
  let T := S.erase i
  have hT : T ⊆ S := erase_subset _ _
  have hcard : (T.card:ℝ)+1 = S.card := by exact_mod_cast card_erase_add_one hi
  have hv (a) : 0 ≤ futureCharge T w g P i a :=
    add_nonneg (hg i a) (sum_nonneg fun j _ => sum_nonneg fun b _ =>
      mul_nonneg (hw j b) (add_nonneg (hp _ _ _ _) (hp _ _ _ _)))
  obtain ⟨a,ha,ha'⟩ := chooseCheap (hw i) (f i) _ hv (B i) (hb i hi)
    (by rw [hm i hi];linarith [Nat.cast_nonneg (α := ℝ) T.card])
  let U := fun j => B j ∪ bad i a j
  let H := afterPick g P i a
  have hU (j) (hj : j ∈ T) : ∑ b ∈ U j,w j b ≤ s-T.card := by
    refine (forbiddenCost _ (hw j) _ _ _ (hb j (hT hj))
      (he i hi j (hT hj) (mem_erase.mp hj).1.symm a)).trans ?_
    linarith
  obtain ⟨x,hx,hx'⟩ := ih T (erase_ssubset hi) U H
    (fun j b => add_nonneg (hg j b) (add_nonneg (hp _ _ _ _) (hp _ _ _ _)))
    (fun j hj => hm j (hT hj)) hU
    (fun j hj k hk => he j (hT hj) k (hT hk))
    (fun j hj k hk => hs j (hT hj) k (hT hk))
    (fun j hj k hk => hu j (hT hj) k (hT hk))
  refine ⟨Function.update x i a,validAfter S B bad i a ha x
    (fun j hj h b => hs i hi j hj h a b) hx,?_⟩
  rw [costStep S f g P i hi a x (hd i a)]
  have hsp : spent S w g = (∑ b,w i b*g i b)+spent T w g :=
    (add_sum_erase _ _ hi).symm
  have hch := chargeBudget S w g P i hi hD (hu i hi)
  have hpa := spentAfter T w g P i a
  unfold Q at hi'
  unfold H at hx'
  unfold T at hx' hsp hpa ha'
  linarith

end Formula
end
end
end Multipartite
