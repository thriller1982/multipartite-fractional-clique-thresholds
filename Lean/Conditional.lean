module
public import TargetsJ
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula

open Transfer

theorem tower {I J : Finset (Fin r)} (h : I ⊆ J) (z : Mass r n) :
    av I (av J z) = av I z := by
  have he (w : Mass r n) : ∑ a,av I (av J z) a*w a = ∑ a,av I z a*w a := by
    rw [avSymm,avSymm J,avFix J _ (supportedMono (avSupported I w) h),avSymm]
  funext a
  simpa [Pi.single_apply] using he (Pi.single a 1)

theorem avLe (I : Finset (Fin r)) (a : Word r n) {z w : Mass r n}
    (h : ∀ b ∈ block I a,z b ≤ w b) : av I z a ≤ av I w a := by
  rw [avEq,avEq]
  exact mul_le_mul_of_nonneg_left (sum_le_sum h) (by positivity)

theorem avConst (I : Finset (Fin r)) (a : Word r n) (x : ℝ) :
    av I (fun _ => x) a = x := congrFun (avFix I _ (fun _ _ _ => rfl)) a

theorem avSub (I : Finset (Fin r)) (a : Word r n) (z w : Mass r n) :
    av I (fun b => z b-w b) a = av I z a-av I w a := by
  simp only [avEq,sum_sub_distrib,mul_sub]

theorem avBound (I : Finset (Fin r)) (a : Word r n) {z : Mass r n} {B : ℝ}
    (h : ∀ b,|z b| ≤ B) : |av I z a| ≤ B := by
  exact abs_le.mpr ⟨(avConst I a (-B)).symm.le.trans
    (avLe I a fun b _ => (abs_le.mp (h b)).1),
    (avLe I a fun b _ => (abs_le.mp (h b)).2).trans_eq (avConst I a B)⟩

theorem avPair (hr : 3 ≤ r) (hn : 0 < n) (z : Mass r n) (a : Word r n)
    (i j : Fin r) (h : i ≠ j) :
    av {i,j} z a = ((n:ℝ)^(r-2))⁻¹ * pair z i (a i) j (a j) := by
  have hc : ((block {i,j} a).card : ℝ) = (n:ℝ)^(r-2) := by
    rw [← pairConst hr hn i (a i) j (a j) h]
    simp [pair,block]
  rw [avEq,hc]
  simp [block,pair,sum_filter]

theorem avProj (hr : 3 ≤ r) (z : Mass r n) (p : Pair r) :
    av (positions p) (proj z) = av (positions p) z := by
  have he (w : Mass r n) :
      ∑ a,av (positions p) (proj z) a*w a = ∑ a,av (positions p) z a*w a := by
    rw [avSymm,projSymm,projFix hr p (avSupported _ _),avSymm]
  funext a
  simpa [Pi.single_apply] using he (Pi.single a 1)

def amp (r : ℕ) : ℝ := Fintype.card (Pair r) + ((r-2:ℕ):ℝ)*r + (r-1).choose 2 + 1

theorem ampPos (r : ℕ) : 0 < amp r := by unfold amp;positivity

theorem projBound (hr : 3 ≤ r) {z : Mass r n} {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ p : Pair r,∀ a,|av (positions p) z a| ≤ B) (a : Word r n) :
    |proj z a| ≤ amp r * B := by
  have hs (i : Fin r) (b : Word r n) : |av {i} z b| ≤ B := by
    let _ : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr (by omega)
    obtain ⟨j,hj⟩ := exists_ne i
    obtain ⟨p,hp⟩ : ∃ p : Pair r, {i} ⊆ positions p := by
      rcases lt_or_gt_of_ne hj with g|g
      · exact ⟨⟨(j,i),g⟩,by simp [positions]⟩
      · exact ⟨⟨(i,j),g⟩,by simp [positions]⟩
    rw [← tower hp]
    exact avBound _ _ (h p)
  let i : Fin r := ⟨0,by omega⟩
  have he : |av ∅ z a| ≤ B := by
    rw [← tower (empty_subset ({i} : Finset (Fin r)))]
    exact avBound _ _ (hs i)
  have h1 := (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (s := univ) fun p _ => h p a)
  have h2 := (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (s := univ) fun j _ => hs j a)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,positions] at h1 h2
  rw [projEq]
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_sub _ _) _).trans ?_)
  simp only [abs_mul,Nat.abs_cast]
  unfold amp
  nlinarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) (r-2)),
    mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) ((r-1).choose 2))]

end Formula
end
end
end Multipartite
