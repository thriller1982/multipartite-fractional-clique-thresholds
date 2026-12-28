module
public import PartialCost
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula

variable {ι α : Type} [DecidableEq ι] [DecidableEq α] [Fintype α] [Nonempty α]

def admissiblePick (S : Finset ι) (B : ι → Finset α) (bad : ι → α → ι → Finset α) (x : ι → α) :=
  ∀ i ∈ S,x i ∉ B i ∧ ∀ j ∈ S,i ≠ j → x j ∉ bad i (x i) j

def futureCharge (T : Finset ι) (w g : ι → α → ℝ) (P : ι → α → ι → α → ℝ) (i : ι) (a : α) :=
  g i a + ∑ j ∈ T,∑ b,w j b*charge P i a j b

def spent (T : Finset ι) (w g : ι → α → ℝ) := ∑ i ∈ T,∑ a,w i a*g i a

omit [DecidableEq α] [Nonempty α] in
theorem chargeBudget (S : Finset ι) (w g : ι → α → ℝ) (P : ι → α → ι → α → ℝ) (i : ι)
    (hi : i ∈ S) {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ j ∈ S,i ≠ j → ∑ a,w i a*(∑ b,w j b*charge P i a j b) ≤ D) :
    (∑ a,w i a*futureCharge (S.erase i) w g P i a) + ((S.erase i).card:ℝ)^2*D ≤
      (∑ a,w i a*g i a) + (S.card:ℝ)^2*D := by
  let T := S.erase i
  have he : (T.card:ℝ)+1 = S.card := by exact_mod_cast card_erase_add_one hi
  unfold futureCharge
  simp only [mul_add,sum_add_distrib]
  have h : (∑ a,w i a*(∑ j ∈ T,∑ b,w j b*charge P i a j b)) ≤ (T.card:ℝ)*D := by
    simp_rw [mul_sum]
    rw [sum_comm]
    have h1 := sum_le_sum (s := T) fun j hj => hb j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm
    simpa only [sum_const,nsmul_eq_mul,mul_sum] using h1
  rw [← he]
  change _ + _ + (T.card:ℝ)^2*D ≤ _
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) T.card) hD]

omit [DecidableEq α] [Nonempty α] [DecidableEq ι] in
theorem spentAfter (S : Finset ι) (w g : ι → α → ℝ) (P : ι → α → ι → α → ℝ)
    (i : ι) (a : α) :
    g i a+spent S w (afterPick g P i a) = spent S w g+futureCharge S w g P i a := by
  simp only [spent,afterPick,futureCharge,mul_add,sum_add_distrib]
  ring

omit [Fintype α] [Nonempty α] in
theorem validAfter (S : Finset ι) (B : ι → Finset α) (bad : ι → α → ι → Finset α)
    (i : ι) (a : α) (ha : a ∉ B i) (x : ι → α)
    (hs : ∀ j ∈ S,i ≠ j → ∀ b,a ∈ bad j b i → b ∈ bad i a j)
    (hx : admissiblePick (S.erase i) (fun j => B j ∪ bad i a j) bad x) :
    admissiblePick S B bad (Function.update x i a) := by
  intro j hj
  by_cases h : j = i
  · subst j
    rw [Function.update_self]
    refine ⟨ha,fun k hk hne => ?_⟩
    rw [Function.update_of_ne hne.symm]
    exact fun hh => (hx k (mem_erase.mpr ⟨hne.symm,hk⟩)).1 (mem_union_right _ hh)
  obtain ⟨h1,h2⟩ := hx j (mem_erase.mpr ⟨h,hj⟩)
  rw [Function.update_of_ne h]
  refine ⟨fun hh => h1 (mem_union_left _ hh),fun k hk hne => ?_⟩
  by_cases hk' : k = i
  · subst k
    rw [Function.update_self]
    exact fun hh => h1 (mem_union_right _ (hs j hj (Ne.symm h) _ hh))
  rw [Function.update_of_ne hk']
  exact h2 k (mem_erase.mpr ⟨hk',hk⟩) hne

end Formula
end
end
end Multipartite
