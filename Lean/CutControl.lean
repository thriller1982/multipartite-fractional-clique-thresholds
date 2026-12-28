module
public import EnergySum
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

def flag (b : α → Bool) (x : α) : ℝ := if b x then 1 else 0
def rectangle (b c : α → Bool) (x y : α) := flag b x * flag c y

omit [Fintype α] [Nonempty α] in
theorem flagRange (b : α → Bool) (x : α) : 0 ≤ flag b x ∧ flag b x ≤ 1 := by
  unfold flag;split <;> norm_num

omit [Fintype α] [Nonempty α] in
theorem rectConst {P : Cuts α} {b c : α → Bool} (hb : b ∈ P) (hc : c ∈ P) :
    onTiles P (rectangle b c) := by
  intro x y a d hx hy
  unfold rectangle flag
  rw [hx b hb,hy c hc]

theorem squareAvg (f : α → α → ℝ) :
    (E₂ fun x y => |f x y|)^2 ≤ E₂ fun x y => f x y^2 := by
  have hh := jensen (fun z : α × α => f z.1 z.2)
  rw [prodE,prodE (fun z : α × α => f z.1 z.2 ^ 2)] at hh
  exact hh

theorem rectMove (P : Cuts α) (f : α → α → ℝ) (b c : α → Bool) {d : ℝ} (hd : 0 < d)
    (h : ∀ R : Cuts α,P ⊆ R → R.card ≤ P.card+2 → energyOf R f-energyOf P f ≤ d^2) :
    E₂ (fun x y => rectangle b c x y * (tile P f x y-f x y)) ≤ d := by
  let Q := insert b (insert c P)
  have hq : P ⊆ Q := fun x hx => mem_insert_of_mem (mem_insert_of_mem hx)
  have hc : Q.card ≤ P.card+2 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ (card_insert_le _ _))
  have hs := projectPair Q f (rectangle b c)
    (rectConst (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _)))
  have hv : E₂ (fun x y => |tile Q f x y-tile P f x y|) ≤ d := by
    apply le_of_sq_le_sq _ hd.le
    exact (squareAvg _).trans ((energyDiff hq f).le.trans (h Q hq hc))
  simp only [mul_sub,sub₂,← hs]
  rw [← sub₂]
  refine le_trans (mono₂ ?_) hv
  intro x y
  rw [← mul_sub,abs_sub_comm]
  have h1 := flagRange b x
  have h2 := flagRange c y
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg h1.1 h2.1)).trans
    (mul_le_of_le_one_left (abs_nonneg _) ((mul_le_of_le_one_left h2.1 h1.2).trans h2.2))

omit [Nonempty α] in
theorem replaceFlag (f g : α → ℝ) {B : ℝ} (hf : ∀ x,0 ≤ f x ∧ f x ≤ B) :
    ∃ b : α → Bool,E₀ (fun x => f x*g x) ≤ B*E₀ (fun x => flag b x*g x) := by
  refine ⟨fun x => decide (0 ≤ g x),?_⟩
  rw [← mulE]
  refine monoE fun x => ?_
  by_cases h : 0 ≤ g x
  · simp [flag,h,mul_le_mul_of_nonneg_right (hf x).2 h]
  simp [flag,h,mul_nonpos_of_nonneg_of_nonpos (hf x).1 (le_of_not_ge h)]

end Sampling
end Sample
namespace Formula

end Formula
end
end
end Multipartite
