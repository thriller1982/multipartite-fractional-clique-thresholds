module
public import SoftPrice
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

abbrev Cuts (α : Type) := Finset (α → Bool)

variable {α : Type} [Fintype α]

def same (P : Cuts α) (x y : α) := ∀ b ∈ P,b x = b y
abbrev Cell (P : Cuts α) (x : α) := {y // same P x y}

instance cellNonempty (P : Cuts α) (x : α) : Nonempty (Cell P x) :=
  ⟨⟨x,fun _ _ => rfl⟩⟩

def cellMean (P : Cuts α) (f : α → ℝ) (x : α) := E₀ fun y : Cell P x => f y.val

omit [Fintype α] in
theorem sameRefl (P : Cuts α) (x : α) : same P x x := fun _ _ => rfl

omit [Fintype α] in
theorem sameSymm {P : Cuts α} {x y : α} (h : same P x y) : same P y x :=
  fun b hb => (h b hb).symm

omit [Fintype α] in
theorem sameTrans {P : Cuts α} {x y z : α} (h : same P x y) (g : same P y z) : same P x z :=
  fun b hb => (h b hb).trans (g b hb)

omit [Fintype α] in
theorem sameCell {P : Cuts α} {x y : α} (h : same P x y) : same P x = same P y :=
  funext fun _ => propext ⟨sameTrans (sameSymm h),sameTrans h⟩

theorem sameMean {P : Cuts α} (f : α → ℝ) {x y : α} (h : same P x y) :
    cellMean P f x = cellMean P f y := by
  unfold cellMean E₀ Cell
  rw [sameCell h]

theorem cellSum (P : Cuts α) (f : α → ℝ) (x) :
    cellMean P f x = ∑ y,if same P x y then f y/(Fintype.card (Cell P x):ℝ) else 0 := by
  unfold cellMean E₀
  rw [← sum_filter, sum_subtype (F := inferInstanceAs (Fintype (Cell P x))) _ (show ∀ y,y ∈ univ.filter (same P x) ↔ same P x y by simp)]
  simp [div_eq_mul_inv,sum_mul,Cell]

theorem meanCells (P : Cuts α) (f : α → ℝ) : E₀ (cellMean P f) = E₀ f := by
  unfold E₀
  congr 1
  simp_rw [cellSum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  have h (x) : (if same P x y then f y/(Fintype.card (Cell P x):ℝ) else 0) =
      if same P y x then f y/(Fintype.card (Cell P y):ℝ) else 0 := by
    by_cases hx : same P x y
    · rw [ite_eq_left hx,ite_eq_left (sameSymm hx)]
      unfold Cell
      rw [sameCell hx]
    simp [hx,show ¬same P y x from fun h => hx (sameSymm h)]
  rw [sum_congr rfl (fun x _ => h x),← cellSum P (fun _ => f y)]
  exact constE _

def E₂ (f : α → α → ℝ) := E₀ fun x => E₀ (f x)
def tile (P : Cuts α) (f : α → α → ℝ) (x y : α) :=
  E₀ fun a : Cell P x × Cell P y => f a.1.val a.2.val

theorem prodE {β : Type} [Fintype β] (f : α × β → ℝ) :
    E₀ f = E₀ fun a => E₀ fun b => f (a,b) := by
  simp only [E₀,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,div_eq_mul_inv,← sum_mul]
  ring

theorem tileEq (P : Cuts α) (f : α → α → ℝ) (x y : α) :
    tile P f x y = cellMean P (fun a => cellMean P (f a) y) x := prodE _

theorem tileSame {P : Cuts α} (f : α → α → ℝ) {x y a b : α}
    (hx : same P x a) (hy : same P y b) : tile P f x y = tile P f a b := by
  rw [tileEq,tileEq,sameMean _ hx]
  exact congrArg (fun g => cellMean P g a) (funext fun _ => sameMean _ hy)

theorem tileAvg (P : Cuts α) (f : α → α → ℝ) (x) :
    E₀ (tile P f x) = cellMean P (fun a => E₀ (f a)) x := by
  rw [show tile P f x = (fun y => cellMean P (fun a => cellMean P (f a) y) x) from funext (tileEq P f x)]
  unfold cellMean
  rw [commuteE]
  exact congrArg E₀ (funext fun a => meanCells P (f a.val))

theorem meanTile (P : Cuts α) (f : α → α → ℝ) : E₂ (tile P f) = E₂ f := by
  simp only [E₂,tileAvg,meanCells]

end Sampling
end Sample
namespace Formula

end Formula
end
end
end Multipartite
