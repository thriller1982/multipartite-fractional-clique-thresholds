module
public import Partial
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Signs
open Real
variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem decay {a b z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 ≤ z)
    (h : 4*b ≤ 3*a) : root (b*z) ≤ 39/40*root (a*z) := by
  apply le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0)
    (mul_nonneg (by norm_num) (rootNonneg (mul_nonneg ha hz)))
  rw [rootPow (mul_nonneg hb hz),mul_pow,rootPow (mul_nonneg ha hz)]
  linarith [mul_le_mul_of_nonneg_right h hz,mul_nonneg ha hz]

omit [Fintype κ] in
theorem finish (s t : ι → Bool) (v : {i // s i = t i} → Bool)
    (X : κ → ι → ℝ) :
    ∃ z : ι → Bool, ∀ j,total (X j) z =
      (total (X j) s-total (X j) t)/2 + total (fun i => X j i.val) v := by
  let z (i) := if h : s i = t i then v ⟨i,h⟩ else s i
  refine ⟨z,?_⟩
  intro j
  have h1 (i) : X j i * bit (z i) =
      (X j i * bit (s i) - X j i * bit (t i))/2 +
      (if h : s i = t i then X j i * bit (v ⟨i,h⟩) else 0) := by
    by_cases hi : s i = t i
    · rw [dite_eq_left hi,show z i = _ from dite_eq_left hi,hi];ring
    · rw [dite_eq_right hi,show z i = _ from dite_eq_right hi]
      have he : bit (t i) = -bit (s i) := by
        revert hi;cases s i <;> cases t i <;> norm_num [bit]
      rw [he];ring
  unfold total
  simp_rw [h1]
  rw [sum_add_distrib]
  simp only [div_eq_mul_inv,← sum_mul,sum_sub_distrib]
  congr 1
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => s i = t i)]
  rw [sum_eq_zero (s := (univ : Finset {i // ¬s i = t i})) (by
    intro i _;exact dite_eq_right i.property),add_zero]
  exact sum_congr rfl fun i _ => dite_eq_left i.property

theorem signChoice {V : ℝ} (hv : 0 < V) (a : ℕ) :
    ∀ (α : Type) [Fintype α], Fintype.card α = a → a ≤ Fintype.card κ →
    ∀ X : κ → α → ℝ,(∀ j i,|X j i| ≤ 1) → (∀ j,∑ i,X j i^2 ≤ V) →
    ∃ s : α → Bool,∀ j, |total (X j) s| ≤ 2560*root ((a:ℝ)*Fintype.card κ*V^2) := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro α inst ha hc X hx hv'
    cases isEmpty_or_nonempty α with
    | inl he =>
      have h0 := rootNonneg (show 0 ≤ (a:ℝ)*Fintype.card κ*V^2 by positivity)
      exact ⟨fun _ => true,fun j => by rw [total,Fintype.sum_empty,abs_zero];positivity⟩
    | inr he =>
      obtain ⟨s,t,hs,h1⟩ := partialSigns hv (ha.le.trans hc) X hx hv'
      let p (i) := s i = t i
      let b := Fintype.card {i // p i}
      have h2 : b + (univ.filter fun i => s i ≠ t i).card = a := by
        unfold b;rw [Fintype.card_subtype,← ha,← card_univ]
        exact card_filter_add_card_filter_not p
      rw [ha] at hs
      have h3 : b < a := by omega
      let Y (j : κ) (i : {i // p i}) := X j i.val
      have hy (j) : ∑ i,Y j i^2 ≤ V := by
        have h := hv' j
        rw [← Fintype.sum_subtype_add_sum_subtype p] at h
        exact le_trans (le_add_of_nonneg_right
          (sum_nonneg fun _ _ => sq_nonneg _)) h
      obtain ⟨v,hv''⟩ := ih b h3 _ rfl (h3.le.trans hc) Y (fun j i => hx j i.val) hy
      obtain ⟨z,hz⟩ := finish s t v X
      refine ⟨z,fun j => ?_⟩
      rw [hz]
      refine (abs_add_le _ _).trans ((add_le_add (h1 j) (hv'' j)).trans ?_)
      rw [ha]
      have h4 := decay (Nat.cast_nonneg a) (Nat.cast_nonneg b)
        (show 0 ≤ (Fintype.card κ:ℝ)*V^2 by positivity)
        (by exact_mod_cast (show 4*b ≤ 3*a by omega))
      rw [← mul_assoc (b:ℝ),← mul_assoc (a:ℝ)] at h4
      linarith

end Signs
end
end
end Multipartite
