module
public import Coarse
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

variable {C t : ℝ}

def channel (A : Supply r C) (ht : t ∈ Set.Icc (0:ℝ) 1) (i j : Fin r) (a b : Fin A.n) :=
  (moveTable A.cert ht).val i a j b

theorem channelBlend (A : Supply r C) (ht : t ∈ Set.Icc (0:ℝ) 1) (i j : Fin r) (h : i ≠ j)
    (x y) : channel A ht i j x y =
      ((1-t)/(1+t))*tracks A (false,i,j) x y+(2*t/(1+t))*tracks A (true,i,j) x y := by
  have hp : 0 < 1+t := by linarith [ht.1]
  simp only [channel,tracks,moveTable,dite_eq_left h,moved,entryIndex,Bool.false_eq_true,
    ite_false,ite_true]
  field_simp;ring

theorem tileCombo {α : Type} [Fintype α] (P : Cuts α) (f g : α → α → ℝ) (a b : ℝ) (x y) :
    tile P (fun i j => a*f i j+b*g i j) x y = a*tile P f x y+b*tile P g x y := by
  simp only [tile,addE,mulE]

theorem channelDiff (A : Supply r C) (ht : t ∈ Set.Icc (0:ℝ) 1) (i j : Fin r) (h : i ≠ j)
    {P Q : Cuts (Fin A.n)} (hp : P ⊆ Q) {d : ℝ}
    (hd : powerSum Q (tracks A)-powerSum P (tracks A) ≤ d) :
    E₂ (fun x y => (tile Q (channel A ht i j) x y-tile P (channel A ht i j) x y)^2) ≤ d := by
  let _ : NeZero A.n := ⟨A.pos.ne'⟩
  let a := (1-t)/(1+t)
  let b := 2*t/(1+t)
  have ht' := ht.1
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr ht.2) (by positivity)
  have hb : 0 ≤ b := by unfold b;positivity
  have he : a+b = 1 := by unfold a b;field_simp;ring
  let f := tracks A (false,i,j)
  let g := tracks A (true,i,j)
  have hf : channel A ht i j = fun x y => a*f x y+b*g x y :=
    funext fun x => funext fun y => channelBlend A ht i j h x y
  have hh (u v : ℝ) : (a*u+b*v)^2 ≤ a*u^2+b*v^2 := by
    rw [show b = 1-a by linarith]
    have h0 : 0 ≤ a*(1-a)*(u-v)^2 :=
      mul_nonneg (mul_nonneg ha (by linarith)) (sq_nonneg _)
    linarith
  have hg (x y) : (tile Q (channel A ht i j) x y-tile P (channel A ht i j) x y)^2 ≤
      a*(tile Q f x y-tile P f x y)^2+b*(tile Q g x y-tile P g x y)^2 := by
    rw [hf,tileCombo,tileCombo,show ∀ w x y z : ℝ,a*w+b*x-(a*y+b*z) = a*(w-y)+b*(x-z) by intros;ring]
    exact hh _ _
  refine (mono₂ hg).trans ?_
  simp only [E₂,addE,mulE]
  have h1 := mul_le_mul_of_nonneg_left ((variation hp (tracks A) (false,i,j)).trans hd) ha
  have h2 := mul_le_mul_of_nonneg_left ((variation hp (tracks A) (true,i,j)).trans hd) hb
  refine (add_le_add h1 h2).trans_eq ?_
  rw [← add_mul,he,one_mul]

end Sampling
end Sample
namespace Formula

end Formula
end
end
end Multipartite
