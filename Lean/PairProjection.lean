module
public import Blocks
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula

def positions (p : Pair r) : Finset (Fin r) := {p.val.1,p.val.2}

theorem avSplit (q p : Pair r) {z : Word r n → ℝ} (hz : supported (positions q) z)
    (a : Word r n) (hne : p ≠ q) :
    av (positions p) z a = av {p.val.1} z a + av {p.val.2} z a - av ∅ z a := by
  have hh : p.val.1 ∉ positions q ∨ p.val.2 ∉ positions q := by
    have h1 := p.property
    have h2 := q.property
    by_contra! h
    apply hne
    simp [positions] at h
    apply Subtype.ext
    apply Prod.ext <;> grind
  rw [avInter hz (positions p),avInter hz {p.val.1},avInter hz {p.val.2}]
  rcases hh with h|h
  · have e : positions p ∩ positions q = {p.val.2} ∩ positions q := by
      ext i
      simp only [positions,mem_inter,mem_insert,mem_singleton] at *
      grind
    rw [e,show ({p.val.1} : Finset (Fin r)) ∩ positions q = ∅ by ext;simp;grind]
    ring
  · have e : positions p ∩ positions q = {p.val.1} ∩ positions q := by
      ext i
      simp only [positions,mem_inter,mem_insert,mem_singleton] at *
      grind
    rw [e,show ({p.val.2} : Finset (Fin r)) ∩ positions q = ∅ by ext;simp;grind]
    ring

theorem singlesEq (q : Pair r) {z : Word r n → ℝ} (hz : supported (positions q) z)
    (a : Word r n) :
    ∑ i,av {i} z a = av {q.val.1} z a + av {q.val.2} z a +
      ((r:ℝ)-2) * av ∅ z a := by
  let c := av ∅ z a
  have he (i : Fin r) : av {i} z a = c +
      (if i = q.val.1 then av {q.val.1} z a-c else 0) +
      (if i = q.val.2 then av {q.val.2} z a-c else 0) := by
    by_cases h : i = q.val.1
    · simp [h,q.property.ne]
    by_cases h' : i = q.val.2
    · simp [h',q.property.ne']
    rw [avInter hz {i},show ({i} : Finset (Fin r)) ∩ positions q = ∅ by
      ext j;simp [positions];grind]
    simp [h,h',c]
  rw [sum_congr rfl (fun i _ => he i)]
  simp [sum_add_distrib,c]
  ring

theorem projFix (hr : 3 ≤ r) (q : Pair r) {z : Word r n → ℝ} (hz : supported (positions q) z) :
    proj z = z := by
  funext a
  let c := av ∅ z a
  let f := fun i : Fin r => av {i} z a
  have he (p : Pair r) : av {p.val.1,p.val.2} z a =
      f p.val.1 + f p.val.2 - c +
      (if p = q then z a - (f q.val.1 + f q.val.2 - c) else 0) := by
    by_cases h : p = q
    · subst p
      rw [ite_eq_left rfl,add_sub_cancel,show av {q.val.1,q.val.2} z = z from avFix _ _ hz]
    simp only [h,ite_false,add_zero]
    exact avSplit q p hz a h
  have hchoose : (r.choose 2:ℝ) = (r:ℝ)-1 + ((r-1).choose 2:ℝ) := by
    have he' : r.choose 2 = r-1 + (r-1).choose 2 := by
      simpa [Nat.sub_add_cancel (show 1 ≤ r by omega)] using Nat.choose_succ_succ (r-1) 1
    rw [he',Nat.cast_add,Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one]
  rw [projEq]
  simp_rw [he]
  simp only [sum_add_distrib,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,
    sum_const,card_univ,cardPair,nsmul_eq_mul,sumPairs hr f,hchoose,
    Nat.cast_sub (by omega : 2 ≤ r),Nat.cast_ofNat]
  unfold f c
  rw [singlesEq q hz]
  ring
theorem projIdempotent (hr : 3 ≤ r) (z : Word r n → ℝ) : proj (proj z) = proj z := by
  have he (w : Word r n → ℝ) : ∑ a,proj (proj z) a * w a = ∑ a,proj z a * w a := by
    rw [projSymm,projPairing,projPairing]
    have hf (I : Finset (Fin r)) (hi : I.card ≤ 2) :
        ∑ a,av I z a * proj w a = ∑ a,av I z a * w a := by
      obtain ⟨s,hsub,_,hc⟩ := exists_subsuperset_card_eq (subset_univ I) hi (by simp;omega)
      obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp hc
      rw [← projSymm]
      rcases lt_or_gt_of_ne hij with h|h
      · rw [projFix hr ⟨(i,j),h⟩ (supportedMono (avSupported I z) hsub)]
      · rw [pair_comm] at hsub
        rw [projFix hr ⟨(j,i),h⟩ (supportedMono (avSupported I z) hsub)]
    have h2 (i j : Fin r) := hf {i,j} (le_trans (card_insert_le _ _) (by simp))
    have h1 (i : Fin r) := hf {i} (by simp)
    simp only [h2,h1,hf ∅ (by simp)]
  funext a
  simpa [Pi.single_apply] using he (Pi.single a 1)

theorem projOrth (hr : 3 ≤ r) (z : Word r n → ℝ) :
    ∑ a,(z a-proj z a)*proj z a = 0 := by
  simp only [sub_mul,sum_sub_distrib,projSymm z (proj z),projIdempotent hr,sub_self]

theorem flattenSimplex (hr : 3 ≤ r) (hn : 0 < n) {z : Word r n → ℝ} (hz : Urn.simplex z) :
    Urn.simplex (fun a => MvPolynomial.eval z (flatten a)) :=
  flatSimplex hn hz ((projMass hr z).trans hz.2) (projOrth hr z)


theorem projMix (hr : 3 ≤ r) (z : Word r n → ℝ) (c d : ℝ) :
    proj (fun a => c+d*proj z a) = fun a => c+d*proj z a := by
  have he (w : Word r n → ℝ) : ∑ a,proj (fun b => c+d*proj z b) a * w a =
      ∑ a,(c+d*proj z a)*w a := by
    rw [projSymm]
    simp only [add_mul,mul_assoc,sum_add_distrib,← mul_sum]
    have hm : ∑ a,proj w a = ∑ a,w a := projMass hr w
    rw [hm,← projSymm (proj z) w,projIdempotent hr]
  funext a
  simpa [Pi.single_apply] using he (Pi.single a 1)

theorem flatFixed (hr : 3 ≤ r) (z : Word r n → ℝ) :
    proj (fun a => MvPolynomial.eval z (flatten a)) = fun a => MvPolynomial.eval z (flatten a) := by
  let u := (N r n:ℝ)⁻¹
  let d := (1-u^2)*(1-residual z)^(N r n^4)
  have he : (fun a => MvPolynomial.eval z (flatten a)) =
      fun a => (u-d*u)+d*proj z a := by
    funext a
    rw [flatEval]
    unfold u d proj
    ring
  rw [he,projMix hr]

theorem flatOnSection {z : Word r n → ℝ} (h : proj z = z) (a : Word r n) :
    MvPolynomial.eval z (flatten a) =
      (1-(N r n : ℝ)⁻¹^2)*z a + (N r n : ℝ)⁻¹^2 * (N r n : ℝ)⁻¹ := by
  have he (b) : MvPolynomial.eval z (project b) = z b := congrFun h b
  rw [flatEval]
  simp [residual,he]
  ring

end Formula
end
end
end Multipartite
