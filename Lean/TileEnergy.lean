module
public import Cells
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

variable {α : Type} [Fintype α]

def onTiles (P : Cuts α) (g : α → α → ℝ) :=
  ∀ ⦃x y a b⦄,same P x a → same P y b → g x y = g a b

theorem projectPair (P : Cuts α) (f g : α → α → ℝ) (hg : onTiles P g) :
    E₂ (fun x y => g x y * tile P f x y) = E₂ (fun x y => g x y * f x y) := by
  rw [← meanTile P (fun x y => g x y * f x y)]
  congr 1
  funext x y
  unfold tile
  rw [← mulE]
  exact congrArg E₀ (funext fun a => by rw [hg a.1.property a.2.property])

theorem meanDifference (f g : α → ℝ) :
    E₀ (fun a => f a-g a) = E₀ f-E₀ g := by simp [E₀,sum_sub_distrib,sub_div]

theorem linear₂ (f g : α → α → ℝ) (c : ℝ) :
    E₂ (fun x y => c*f x y-g x y) = c*E₂ f-E₂ g := by
  simp only [E₂,meanDifference,mulE]

theorem sub₂ (f g : α → α → ℝ) :
    E₂ (fun x y => f x y-g x y) = E₂ f-E₂ g := by simp only [E₂,meanDifference]

theorem mul₂ (f : α → α → ℝ) (c : ℝ) :
    E₂ (fun x y => c*f x y) = c*E₂ f := by simp only [E₂,mulE]

theorem mono₂ {f g : α → α → ℝ} (h : ∀ x y,f x y ≤ g x y) : E₂ f ≤ E₂ g :=
  monoE fun x => monoE (h x)

theorem const₂ [Nonempty α] (c : ℝ) : E₂ (fun _ _ : α => c) = c := by simp [E₂,constE]

def energyOf (P : Cuts α) (f : α → α → ℝ) := E₂ fun x y => tile P f x y ^ 2

theorem tileRefines {P Q : Cuts α} (h : P ⊆ Q) (f : α → α → ℝ) :
    onTiles Q (tile P f) :=
  fun _ _ _ _ hx hy => tileSame f (fun d hd => hx d (h hd)) (fun d hd => hy d (h hd))

theorem energyDiff {P Q : Cuts α} (h : P ⊆ Q) (f : α → α → ℝ) :
    E₂ (fun x y => (tile Q f x y-tile P f x y)^2) = energyOf Q f-energyOf P f := by
  have he := (projectPair Q f _ (tileRefines h f)).trans
    (projectPair P f _ (tileRefines (Subset.refl P) f)).symm
  have hh (x y) : (tile Q f x y-tile P f x y)^2 =
      tile Q f x y^2-(2*(tile P f x y*tile Q f x y)-tile P f x y^2) := by ring
  simp only [hh,sub₂,mul₂,he,energyOf,sq]
  ring

theorem energyMono [Nonempty α] {P Q : Cuts α} (h : P ⊆ Q) (f : α → α → ℝ) :
    energyOf P f ≤ energyOf Q f := by
  rw [← sub_nonneg,← energyDiff h]
  exact (const₂ (α := α) _).symm.le.trans (mono₂ fun x y => sq_nonneg _)

theorem tileRange {L H : ℝ} {f : α → α → ℝ} (hf : ∀ x y,L ≤ f x y ∧ f x y ≤ H)
    (P : Cuts α) (x y) : L ≤ tile P f x y ∧ tile P f x y ≤ H := by
  unfold tile
  exact ⟨(constE (α := Cell P x × Cell P y) _).symm.le.trans (monoE fun a => (hf a.1.val a.2.val).1),
    (monoE (g := fun _ => H) fun a : Cell P x × Cell P y => (hf a.1.val a.2.val).2).trans_eq (constE _)⟩

end Sampling
end Sample
namespace Formula

end Formula
end
end
end Multipartite
