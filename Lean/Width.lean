module
public import Arrangement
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

variable {P : Cuts (Fin n)} [NeZero n] [NeZero m]

omit [NeZero n] [NeZero m] in
theorem planPair (L : Plan m n P) (f : Fin n → Fin n → ℝ) :
    E₀ (fun i => E₀ fun j => E₀ fun x => E₀ fun y => f (L.atIndex i x) (L.atIndex j y)) =
      E₂ f := by
  have h (i) : E₀ (fun j => E₀ fun x => E₀ fun y => f (L.atIndex i x) (L.atIndex j y)) =
      E₀ (fun x => E₀ (f (L.atIndex i x))) := by
    rw [commuteE]
    exact congrArg E₀ (funext fun x => L.uniform _)
  simp_rw [h]
  exact L.uniform (fun x => E₀ (f x))

omit [NeZero n] [NeZero m] in
theorem widthMean (L : Plan m n P) : E₀ L.width ≤ (2:ℝ)^P.card/m := by
  simp only [E₀,Fintype.card_fin]
  exact div_le_div_of_nonneg_right L.total (by positivity)

omit [NeZero m] in
theorem varianceCenter (f : Fin n → ℝ) (z : ℝ) :
    E₀ (fun a => (E₀ f - f a)^2) ≤ E₀ (fun a => (f a-z)^2) := by
  have h (a) : (f a-z)^2 = (E₀ f - f a)^2 + ((2*(E₀ f-z))*f a + (z^2-(E₀ f)^2)) := by ring
  simp only [h,addE,mulE,constE]
  linarith [sq_nonneg (z-E₀ f)]

theorem widthEnergy (L : Plan m n P) (g f : Fin n → Fin n → ℝ)
    (hf : ∀ x y,0 ≤ f x y ∧ f x y ≤ 1) (h : onTiles P f) :
    (E₀ fun i => E₀ fun j => E₀ fun x => E₀ fun y =>
      (E₀ (fun z => g (L.atIndex i x) (L.atIndex j z))-g (L.atIndex i x) (L.atIndex j y))^2) ≤
      2*E₂ (fun x y => (g x y-f x y)^2)+2*((2:ℝ)^P.card/m) := by
  let a := L.atIndex
  have hh (i j x y) : (g (a i x) (a j y)-f (a i x) (a j 0))^2 ≤
      2*(g (a i x) (a j y)-f (a i x) (a j y))^2+2*L.width j := by
    have he : (f (a i x) (a j y)-f (a i x) (a j 0))^2 ≤ L.width j := by
      by_cases hy : same P (a j y) (a j 0)
      · rw [h (sameRefl P (a i x)) hy,sub_self,zero_pow (by decide : 2 ≠ 0)]
        exact L.pos j
      refine le_trans ?_ (L.split _ _ _ hy)
      have h1 := hf (a i x) (a j y)
      have h2 := hf (a i x) (a j 0)
      nlinarith
    linarith [sq_nonneg (g (a i x) (a j y)-2*f (a i x) (a j y)+f (a i x) (a j 0))]
  refine le_trans (monoE fun i => monoE fun j => monoE fun x =>
    (varianceCenter _ (f (a i x) (a j 0))).trans (monoE (hh i j x))) ?_
  simp only [addE,mulE,constE,a]
  rw [planPair L (fun x y => (g x y-f x y)^2)]
  linarith [widthMean L]

end Sampling
end Sample
namespace Formula

end Formula
end
end
end Multipartite
