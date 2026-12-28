module
public import Strata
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

variable {α β : Type} [Fintype α] [Fintype β]
def E₀ (f : α → ℝ) := (∑ a,f a)/(Fintype.card α:ℝ)

theorem constE [Nonempty α] (c : ℝ) : E₀ (fun _ : α => c) = c := by
  have h : 0 < Fintype.card α := Fintype.card_pos
  simp [E₀,mul_div_cancel_left₀ _ (by positivity : (Fintype.card α:ℝ) ≠ 0)]

omit [Fintype β] in
theorem sumE (s : Finset β) (f : β → α → ℝ) :
    E₀ (fun x => ∑ y ∈ s,f y x) = ∑ y ∈ s,E₀ (f y) := by
  unfold E₀
  rw [sum_comm]
  simp [div_eq_mul_inv,sum_mul]

theorem addE (f g : α → ℝ) :
    E₀ (fun x => f x+g x) = E₀ f+E₀ g := by simp [E₀,sum_add_distrib,add_div]

theorem mulE (c : ℝ) (f : α → ℝ) :
    E₀ (fun x => c*f x) = c*E₀ f := by simp [E₀,← mul_sum,mul_div_assoc]

theorem commuteE (f : α → β → ℝ) :
    E₀ (fun x => E₀ (f x)) = E₀ (fun y => E₀ (fun x => f x y)) := by
  simp only [E₀,div_eq_mul_inv,← sum_mul]
  rw [sum_comm];ring

theorem monoE {f g : α → ℝ} (h : ∀ x,f x ≤ g x) : E₀ f ≤ E₀ g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (by positivity)

theorem jensen [Nonempty α] (f : α → ℝ) :
    (E₀ fun x => |f x|)^2 ≤ E₀ fun x => f x^2 := by
  let c := E₀ fun x => |f x|
  have he := monoE (f := fun x => 2*c*|f x|) (g := fun x => f x^2+c^2)
    (fun x => by nlinarith [sq_nonneg (|f x|-c),sq_abs (f x)])
  rw [mulE,addE,constE] at he
  unfold c at *
  linarith

theorem existsLE [Nonempty α] (f : α → ℝ) : ∃ x,f x ≤ E₀ f := by
  obtain ⟨a,_,ha⟩ := exists_min_image univ f univ_nonempty
  exact ⟨a,(constE (α := α) _).symm.le.trans (monoE fun i => ha i (mem_univ _))⟩

variable [DecidableEq α]

theorem replaceE [Nonempty β] (i : α) (F : (α → β) → ℝ) :
    E₀ F = E₀ fun x => E₀ fun y : β => F (Function.update x i y) := by
  let e : (α → β) × β → (α → β) × β := fun p => (Function.update p.1 i p.2,p.1 i)
  have he : Function.Involutive e := by intro p;simp [e]
  have hh := Fintype.sum_equiv he.toPerm (fun p : (α → β) × β => F p.1)
    (fun p => F (Function.update p.1 i p.2)) (by intro p;simp [Function.Involutive.toPerm,e])
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at hh
  have h : E₀ F = E₀ (fun x => E₀ (fun _ : β => F x)) := by simp [constE]
  rw [h]
  simp only [E₀,div_eq_mul_inv,← sum_mul,hh]

abbrev Trial (r m n : ℕ) := Fin r × Fin m → Fin n

theorem pairE [Nonempty β] {i j : α} (h : i ≠ j) (f : β → β → ℝ) :
    E₀ (fun x : α → β => f (x i) (x j)) = E₀ fun a => E₀ (f a) := by
  rw [replaceE i]
  simp only [Function.update_self,Function.update_of_ne h.symm]
  rw [commuteE]
  refine congrArg E₀ (funext fun a => ?_)
  rw [replaceE j]
  simp only [Function.update_self,constE]

theorem crossE [Nonempty β] {i j k : α} (hi : i ≠ j) (hk : k ≠ j)
    (f g : β → β → ℝ) (hf : ∀ a,E₀ (f a) = 0) :
    E₀ (fun x : α → β => f (x i) (x j)*g (x i) (x k)) = 0 := by
  rw [replaceE j]
  simp only [Function.update_of_ne hi,Function.update_of_ne hk,Function.update_self,
    mul_comm (f _ _),mulE,hf,mul_zero,constE]

theorem oneRow [NeZero n] {i j : Fin r} (hij : i ≠ j) (x : Fin m)
    (f : Fin m → Fin n → Fin n → ℝ) (hf : ∀ y a,E₀ (f y a) = 0) :
    E₀ (fun s : Trial r m n => (∑ y,f y (s (i,x)) (s (j,y)))^2) =
      ∑ y,E₀ (fun a => E₀ (fun b => (f y a b)^2)) := by
  simp only [sq,sum_mul]
  simp only [mul_sum]
  rw [sumE _ (fun y (s : Trial r m n) => ∑ z,f y (s (i,x)) (s (j,y))*f z (s (i,x)) (s (j,z)))]
  refine sum_congr rfl fun y _ => ?_
  have h : (i,x) ≠ (j,y) := by simp [hij]
  rw [sumE _ (fun z (s : Trial r m n) => f y (s (i,x)) (s (j,y))*f z (s (i,x)) (s (j,z))),
    sum_eq_single_of_mem y (mem_univ _)]
  · exact pairE h (fun a b => f y a b*f y a b)
  exact fun z _ hz => crossE h (show (j,z) ≠ (j,y) by simp [hz]) (f y) (f z) (hf y)

theorem variance [NeZero n] {i j : Fin r} (hij : i ≠ j) (x : Fin m)
    (f : Fin m → Fin n → Fin n → ℝ) (hf : ∀ y a,E₀ (f y a) = 0) :
    E₀ (fun s : Trial r m n => (E₀ (fun y => f y (s (i,x)) (s (j,y))))^2) =
      (m:ℝ)⁻¹ * E₀ (fun y => E₀ fun a => E₀ (fun b => (f y a b)^2)) := by
  have he (g : Fin m → ℝ) : E₀ g = (m:ℝ)⁻¹ * ∑ y,g y := by
    simp only [E₀,Fintype.card_fin,div_eq_inv_mul]
  simp only [he,mul_pow]
  rw [mulE,oneRow hij x f hf]
  ring

end Sampling
end Sample
namespace Formula

end Formula
end
end
end Multipartite
