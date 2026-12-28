module
public import Profile
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}


def palette (r m : ℕ) : Graph r m where
  adj i x j y := decide (i ≠ j ∧ x.val % (r-1) ≠ y.val % (r-1))
  symm i x j y := by simp [ne_comm]
  within i x y := by simp

theorem paletteDegree (i : Fin r) (x : Fin m) (j : Fin r) (h : i ≠ j) :
    deg (palette r m) i x j +
      (univ.filter fun y : Fin m => x.val % (r-1) = y.val % (r-1)).card = m := by
  simp only [deg,palette,decide_eq_true_eq,and_iff_right h]
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one,add_comm]
  simpa only [card_univ,Fintype.card_fin] using
    (card_filter_add_card_filter_not (s := univ) (fun y : Fin m => x.val % (r-1) = y.val % (r-1)))

theorem paletteBound (hr : 3 ≤ r) (hm : 2 ≤ m) : m-(m/(r-1)+1) ≤ A r m := by
  have hp : 0 < r-1 := by omega
  refine le_A (Nat.sub_le _ _) ⟨palette r m,?_,?_,?_⟩
  · intro i x j k h g
    exact Nat.add_right_cancel ((paletteDegree i x j h).trans (paletteDegree i x k g).symm)
  · intro i x j h
    let s := univ.filter fun y : Fin m => x.val % (r-1) = y.val % (r-1)
    have hb : s.card ≤ m/(r-1)+1 := by
      rw [← card_range (m/(r-1)+1)]
      apply card_le_card_of_injOn (fun y => y.val/(r-1))
      · intro y _
        exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right y.isLt.le))
      · intro y hy z hz he
        change y.val/(r-1) = z.val/(r-1) at he
        have he' := (mem_filter.mp hy).2.symm.trans (mem_filter.mp hz).2
        apply Fin.ext
        exact (Nat.mod_add_div y.val (r-1)).symm.trans (by rw [he,he',Nat.mod_add_div])
    have hd : deg (palette r m) i x j + s.card = m := paletteDegree i x j h
    omega
  · rintro ⟨w,_,hc,he⟩
    have hz (t : Word r m) : w t = 0 := by
      by_contra ht
      let f : Fin r → Fin (r-1) := fun i => ⟨(t i).val % (r-1),Nat.mod_lt _ hp⟩
      have hi : Function.Injective f := by
        intro i j h
        by_contra hn
        have hk := hc t ht i j hn
        exact (of_decide_eq_true hk).2 (congrArg Fin.val h)
      have h := Fintype.card_le_of_injective f hi
      simp at h;omega
    have h := he ⟨0,by omega⟩ ⟨0,by omega⟩ ⟨1,by omega⟩ ⟨1,by omega⟩
      (by simp [palette,Fin.ext_iff,Nat.mod_eq_of_lt (show 1 < r-1 by omega)])
    simp [hz] at h

theorem paletteFloor (hr : 3 ≤ r) (hm : r ≤ m) :
    1-W r m ≤ 3/(r:ℝ) := by
  have h := paletteBound hr (show 2 ≤ m by omega)
  have h1 : m ≤ A r m + (m/(r-1)+1) := Nat.sub_le_iff_le_add.mp h
  have h2 := Nat.div_mul_le_self m (r-1)
  have h3 := Nat.mul_le_mul_right (m/(r-1)) (show r ≤ 2*(r-1) by omega)
  have h4 : m*r ≤ A r m*r+3*m := by
    nlinarith [Nat.mul_le_mul_right r h1]
  have hp : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hq : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have h5 : 1-ratio r m ≤ 3/(r:ℝ) := by
    have h6 : (m:ℝ)*r ≤ (A r m:ℝ)*r+3*m := by exact_mod_cast h4
    unfold ratio
    field_simp
    linarith
  linarith [ratio_le_W r m]

theorem paletteGap (hr : 3 ≤ r) (hm : r ≤ m) :
    threshold r-W r m ≤ 3/(r:ℝ) := by
  linarith [paletteFloor hr hm,threshold_one hr]

open Real

def MiddleParts : Prop := ∀ ε : ℝ,0 < ε → ∃ R : ℕ,∀ r m : ℕ,
  R < r → 3 ≤ r → r ≤ m → 64 ≤ m → ε*r < 3*√(m:ℝ) →
    √(m:ℝ)*(threshold r-W r m) ≤ ε

theorem growingOfMiddle (h : MiddleParts) : GrowingParts := by
  intro ε he
  obtain ⟨R,hR⟩ := h ε he
  refine ⟨R,?_⟩
  intro r m h1 hr hm h2
  rcases lt_or_ge (ε*r) (3*√(m:ℝ)) with h3|h3
  · exact hR r m h1 hr hm h2 h3
  refine (mul_le_mul_of_nonneg_left (paletteGap hr hm) (sqrt_nonneg _)).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ (show 0 < (r:ℝ) by exact_mod_cast (show 0 < r by omega))]
  linarith

theorem assemble (hf : FixedParts) (hm : MiddleParts) (hb : TraceBounds) :
    MainResult := fromTrace hf (growingOfMiddle hm) hb

end
end
end Multipartite
