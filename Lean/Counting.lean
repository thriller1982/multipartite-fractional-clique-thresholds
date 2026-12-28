module
public import WordProduct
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

theorem changeVolume {B d : ℝ} (hb : 1 ≤ B) (f g : Kernels r α) (p : Pair r)
    (hf : ∀ q x y,0 ≤ f q x y ∧ f q x y ≤ B) (hfg : ∀ q,q ≠ p → f q = g q)
    (ht : ∀ b c : α → Bool,test (fun x y => f p x y-g p x y) (flag b) (flag c) ≤ d) :
    volume f-volume g ≤ B^Fintype.card (Pair r)*(B^Fintype.card (Pair r)*d) := by
  unfold volume
  rw [← meanDifference,twoCoordinates p]
  refine (monoE ?_).trans_eq (constE _)
  intro v
  obtain ⟨u,w,hu,hw,h⟩ := splitProduct hb f hf v p
  refine le_trans (le_of_eq ?_) (testBound _ u w (pow_nonneg (zero_le_one.trans hb) _) hu hw ht)
  unfold test
  congr 1
  funext a b
  let z := Function.update (Function.update v p.val.1 a) p.val.2 b
  have he : (∏ q ∈ univ.erase p,factor g z q) = ∏ q ∈ univ.erase p,factor f z q :=
    prod_congr rfl fun q hq => by unfold factor;rw [hfg q (mem_erase.mp hq).1]
  change (∏ q,factor f z q)-(∏ q,factor g z q) = _
  rw [← mul_prod_erase _ _ (mem_univ p),← mul_prod_erase _ (factor g z) (mem_univ p),he,h a b]
  simp only [factor,z,Function.update_of_ne p.property.ne,Function.update_self]
  ring

def mixTiles (P : Cuts α) (f : Kernels r α) (S : Finset (Pair r)) : Kernels r α :=
  fun q => if q ∈ S then tile P (f q) else f q

theorem countTiles {B d : ℝ} (hb : 1 ≤ B) (P : Cuts α) (f : Kernels r α)
    (hf : ∀ q x y,0 ≤ f q x y ∧ f q x y ≤ B) (hc : accurate P f d) (S : Finset (Pair r)) :
    volume (mixTiles P f S)-volume f ≤ S.card*(B^Fintype.card (Pair r)*(B^Fintype.card (Pair r)*d)) := by
  induction S using Finset.induction_on with
  | empty => rw [show mixTiles P f ∅ = f by funext q;simp [mixTiles]];simp
  | @insert p S hp ih =>
    have hu (q x y) : 0 ≤ mixTiles P f (insert p S) q x y ∧ mixTiles P f (insert p S) q x y ≤ B := by
      unfold mixTiles
      split
      · exact tileRange (hf q) _ _ _
      exact hf _ _ _
    have hh := changeVolume hb _ (mixTiles P f S) p hu
      (fun q h => by simp [mixTiles,h]) (d := d) (by simpa [mixTiles,hp] using hc p)
    rw [card_insert_of_notMem hp,Nat.cast_add,Nat.cast_one]
    linarith

end Sampling
end Sample
namespace Formula

end Formula
end
end
end Multipartite
