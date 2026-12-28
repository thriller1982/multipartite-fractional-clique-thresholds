module
public import PushMass
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Transfer

abbrev Split (r n m : ℕ) := Fin r → (Fin n ≃ Fin 2 × Fin m)
def branch (P : Split r n m) (s : Word r 2) : Labels r n m :=
  fun i x => (P i).symm (s i,x)

theorem branchInjective (P : Split r n m) (s : Word r 2) (i) :
    Function.Injective (branch P s i) := by
  intro x y h
  have h1 := (P i).symm.injective h
  exact congrArg Prod.snd h1

theorem coin (i j : Fin r) (hij : i ≠ j) (a b : Fin 2) :
    (∑ t : Word r 2,if t i = a ∧ t j = b then (1:ℝ) else 0) =
    (Fintype.card (Word r 2):ℝ)/4 := by
  let L (x y : Fin 2) := ∑ t : Word r 2, if t i = x ∧ t j = y then (1:ℝ) else 0
  have he (x y) : L x y = L a b := by
    let E : Word r 2 ≃ Word r 2 := Equiv.piCongrRight fun k =>
      if k = i then Equiv.swap a x else Equiv.swap b y
    unfold L
    rw [← Equiv.sum_comp E]
    apply sum_congr rfl
    intro t _
    have hi : E t i = x ↔ t i = a := by
      change (if i = i then Equiv.swap a x else Equiv.swap b y) (t i) = x ↔ _
      rw [ite_eq_left rfl,← Equiv.eq_symm_apply];simp
    have hj : E t j = y ↔ t j = b := by
      change (if j = i then Equiv.swap a x else Equiv.swap b y) (t j) = y ↔ _
      rw [ite_eq_right hij.symm,← Equiv.eq_symm_apply];simp
    simp only [hi,hj]
  have ht : ∑ x,∑ y,L x y = (Fintype.card (Word r 2):ℝ) := by
    unfold L
    simp_rw [sum_comm (s := (univ : Finset (Fin 2))) (t := (univ : Finset (Word r 2)))]
    simp [ite_and]
  simp_rw [he] at ht
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at ht
  change L a b = _
  linarith

def Near (A X : Table r n) (δ : ℝ) := ∃ w : Mass r n,(∀ t,0 ≤ w t) ∧
    ∀ i x j y,i ≠ j → |pair w i x j y-X.val i x j y| ≤ δ*A.val i x j y

theorem glue {A X : Table r n} {δ : ℝ} (P : Split r n m)
    (h : ∀ s,Near (resample A (branch P s)) (resample X (branch P s)) δ) :
    Near A X δ := by
  choose w hw hpair using h
  let v (s) := pushMass (branch P s) (w s)
  let N := (Fintype.card (Word r 2):ℝ)
  let : Nonempty (Word r 2) := ⟨fun _ => 0⟩
  have hp : 0 < N := by unfold N;exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Word r 2))
  have hq : 0 ≤ 4/N := by positivity
  refine ⟨fun t => (4/N)*∑ s,v s t, fun t => mul_nonneg hq
    (sum_nonneg fun s _ => pushPos _ (hw s) _),?_⟩
  intro i x j y hij
  let k (s : Word r 2) : ℝ := if s i = (P i x).1 ∧ s j = (P j y).1 then 1 else 0
  have hk : ∑ s,k s = N/4 := coin i j hij _ _
  have bound (s) : |pair (v s) i x j y-k s*X.val i x j y| ≤ k s*(δ*A.val i x j y) := by
    have eq (a : Fin r) (z : Fin n) (b : Fin m) :
        branch P s a b = z ↔ (s a,b) = P a z := (P a).symm_apply_eq
    by_cases e : s i = (P i x).1 ∧ s j = (P j y).1
    · have hx : branch P s i (P i x).2 = x := (eq _ _ _).mpr (by rw [e.1])
      have hy : branch P s j (P j y).2 = y := (eq _ _ _).mpr (by rw [e.2])
      unfold v
      rw [pushInjective _ (branchInjective P s) _ _ _ _ _ _ _ hx hy]
      simpa only [k,ite_eq_left e,one_mul,resample,hx,hy] using
        hpair s i (P i x).2 j (P j y).2 hij
    · have hn (a b) : ¬(branch P s i a = x ∧ branch P s j b = y) := fun hh =>
        e ⟨congrArg Prod.fst ((eq _ _ _).mp hh.1),congrArg Prod.fst ((eq _ _ _).mp hh.2)⟩
      simp [v,pushMissing _ _ i x j y hn,k,e]
  have ht := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ) fun s _ => bound s)
  rw [sum_sub_distrib,← sum_mul,← sum_mul,hk] at ht
  rw [pairLinear,show 4/N*∑ u,pair (v u) i x j y - X.val i x j y =
    4/N*((∑ u,pair (v u) i x j y)-N/4*X.val i x j y) by field_simp,
    abs_mul,abs_of_nonneg hq]
  exact (mul_le_mul_of_nonneg_left ht hq).trans_eq (by field_simp)

end Transfer
end
end
end Multipartite
