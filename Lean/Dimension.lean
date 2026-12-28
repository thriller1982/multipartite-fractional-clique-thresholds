module
public import Scale
import Mathlib.Data.Nat.Choose.Bounds
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula

theorem supportSize (hr : 3 ≤ r) (hn : r ≤ n) :
    Fintype.card (J r n) ≤ (r*n)^2 := by
  let z : Fin n := ⟨0, by omega⟩
  let f (p : Single r n × Single r n) : Word r n := fun i =>
    if i = p.1.1 then p.1.2 else if i = p.2.1 then p.2.2 else z
  have he (w : J r n) : ∃ p, f p = w.val := by
    obtain ⟨s,hsub,_,hc⟩ := exists_subsuperset_card_eq (subset_univ _) w.property
      (by simp;omega)
    obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hc
    refine ⟨((a,w.val a),(b,w.val b)),?_⟩
    funext i
    by_cases ha : i = a
    · simp [f,ha]
    by_cases hb : i = b
    · simp [f,hb,hab.symm]
    have hz : (w.val i).val = 0 := by
      by_contra hi
      have := hsub (mem_filter.mpr ⟨mem_univ i,hi⟩)
      simp [ha,hb] at this
    simp [f,ha,hb];exact Fin.ext hz.symm
  choose g hg using he
  have h : Function.Injective g := by
    intro a b eq
    exact Subtype.ext ((hg a).symm.trans ((congrArg f eq).trans (hg b)))
  simpa [Single,sq] using Fintype.card_le_of_injective g h

theorem twiceSupport (hr : 3 ≤ r) (hn : r ≤ n) :
    2 * Fintype.card (J r n) ≤ R r n := by
  have h : 2*r ≤ 1+r*n := by nlinarith
  have h' : r ≤ r.choose 2 := by
    rw [Nat.choose_two_right,Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    exact Nat.mul_le_mul_left _ (by omega)
  refine (Nat.mul_le_mul_left 2 (supportSize hr hn)).trans ?_
  unfold R D
  rw [show 2*(r*n)^2 = 2*r*(r*n^2) by ring]
  exact Nat.mul_le_mul h (Nat.mul_le_mul_right _ h')

theorem lowerChoose {x y : ℕ} (h : x*y ≤ 2*m+1) :
    x^y ≤ (2*m+y).choose y := by
  have hh := Nat.pow_le_choose (α := ℝ) y (2*m+y)
  rw [show 2*m+y+1-y = 2*m+1 by omega,div_le_iff₀ (by positivity)] at hh
  have he : x^y*Nat.factorial y ≤ (2*m+1)^y := by
    refine (Nat.mul_le_mul_left _ (Nat.factorial_le_pow y)).trans ?_
    rw [← mul_pow];exact Nat.pow_le_pow_left h _
  apply le_of_mul_le_mul_right _ (Nat.factorial_pos y)
  exact he.trans (by exact_mod_cast hh)

theorem monomialCount (hr : 3 ≤ r) (hn : r ≤ n) :
    Fintype.card (Mon r n) ≤ Q r n := by
  obtain ⟨hx,_,hy⟩ := sizes hr hn
  have h1 := Fintype.card_le_of_injective (fun x : Mon r n => x.val) Subtype.val_injective
  rw [Fintype.card_fun,Fintype.card_fin] at h1
  refine h1.trans (le_trans ?_ (lowerChoose (x := 2*N r n^3) ?_))
  · refine (Nat.pow_le_pow_left (show k r n+1 ≤ (2*N r n^3)^2 by
      unfold k
      have hh := Nat.pow_le_pow_left hx 6
      nlinarith) _).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by positivity) (twiceSupport hr hn)
  · have h2 := Nat.mul_le_mul_left (2*N r n^3) hy
    have h3 := Nat.mul_le_mul_left (2*N r n^5) (show 1 ≤ N r n by omega)
    unfold k
    nlinarith

end Formula
end
end
end Multipartite
