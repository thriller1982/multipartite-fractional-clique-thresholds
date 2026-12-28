module
public import WeakTiles
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula
end Formula
namespace Sample
namespace Sampling
open Formula Real

variable {α : Type} [Fintype α] [Nonempty α]

abbrev Kernels (r : ℕ) (α : Type) := Pair r → α → α → ℝ

def factor (f : Kernels r α) (v : Fin r → α) (p : Pair r) :=
  f p (v p.val.1) (v p.val.2)

def volume (f : Kernels r α) := E₀ fun v => ∏ q,factor f v q

omit [Fintype α] [Nonempty α] in
theorem notBoth (p q : Pair r) (h : q ≠ p) :
    p.val.1 ∉ positions q ∨ p.val.2 ∉ positions q := by
  have h1 := p.property
  have h2 := q.property
  by_contra! he
  apply h
  simp [positions] at he
  apply Subtype.ext
  apply Prod.ext <;> grind

omit [Fintype α] [Nonempty α] in
theorem insensitive (f : Kernels r α) (v : Fin r → α) (p : Pair r) (i : Fin r)
    (h : i ∉ positions p) (x) : factor f (Function.update v i x) p = factor f v p := by
  simp [positions] at h
  simp [factor,Ne.symm h.1,Ne.symm h.2]

omit [Fintype α] [Nonempty α] in
theorem splitProduct {B : ℝ} (hb : 1 ≤ B) (f : Kernels r α)
    (hf : ∀ q x y,0 ≤ f q x y ∧ f q x y ≤ B) (v : Fin r → α) (p : Pair r) :
    ∃ u w : α → ℝ,(∀ a,0 ≤ u a ∧ u a ≤ B^Fintype.card (Pair r)) ∧
      (∀ a,0 ≤ w a ∧ w a ≤ B^Fintype.card (Pair r)) ∧
      ∀ a b,(∏ q ∈ univ.erase p,factor f
        (Function.update (Function.update v p.val.1 a) p.val.2 b) q) = u a*w b := by
  let S := univ.erase p
  let H := fun q : Pair r => p.val.1 ∈ positions q
  let U := S.filter H
  let V := S.filter fun q => ¬H q
  have bound (T : Finset (Pair r)) (x : Fin r → α) :
      0 ≤ ∏ q ∈ T,factor f x q ∧ ∏ q ∈ T,factor f x q ≤ B^Fintype.card (Pair r) := by
    refine ⟨prod_nonneg fun q _ => (hf q _ _).1,?_⟩
    have h := prod_le_prod₀ (s := T) (f := factor f x) (g := fun _ => B)
      (fun q _ => (hf q _ _).1) (fun q _ => (hf q _ _).2)
    rw [prod_const] at h
    exact h.trans (pow_le_pow_right₀ hb (card_le_univ _))
  refine ⟨fun a => ∏ q ∈ U,factor f (Function.update v p.val.1 a) q,
    fun b => ∏ q ∈ V,factor f (Function.update v p.val.2 b) q,
    fun _ => bound U _,fun _ => bound V _,fun a b => ?_⟩
  rw [← prod_filter_mul_prod_filter_not S H]
  congr 1
  · refine prod_congr rfl fun q hq => ?_
    obtain ⟨hq,h1⟩ := mem_filter.mp hq
    exact insensitive _ _ _ _ ((notBoth p q (mem_erase.mp hq).1).resolve_left (not_not.mpr h1)) b
  refine prod_congr rfl fun q hq => ?_
  rw [Function.update_comm p.property.ne]
  exact insensitive _ _ _ _ (mem_filter.mp hq).2 a

theorem twoCoordinates (p : Pair r) (F : (Fin r → α) → ℝ) :
    E₀ F = E₀ fun v => E₂ fun a b =>
      F (Function.update (Function.update v p.val.1 a) p.val.2 b) := by
  rw [replaceE p.val.2 F]
  exact replaceE p.val.1 _

end Sampling
end Sample
namespace Formula

end Formula
end
end
end Multipartite
