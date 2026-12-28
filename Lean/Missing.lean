module
public import Conditional
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula

open Transfer

def atPair (T : Table r n) (p : Pair r) (a : Word r n) :=
  T.val p.val.1 (a p.val.1) p.val.2 (a p.val.2)

theorem atSupported (T : Table r n) (p : Pair r) : supported (positions p) (atPair T p) := by
  intro a b hb
  have hh := (mem_filter.mp hb).2
  unfold atPair
  rw [hh _ (by simp [positions]),hh _ (by simp [positions])]

theorem avRow (hr : 3 ≤ r) (hn : 0 < n) (T : Table r n) (a : Word r n) (i j : Fin r)
    (hij : i ≠ j) :
    av {i} (fun b => T.val i (b i) j (b j)) a = avg T i (a i) j := by
  let z := fun b : Word r n => T.val i (b i) j (b j)
  have he (y : Fin n) : pair z i (a i) j y = T.val i (a i) j y * (n:ℝ)^(r-2) := by
    rw [← pairConst hr hn i (a i) j y hij]
    unfold pair
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    split
    next h => simp [z,h.1,h.2]
    simp
  have hs := pairSum z i (a i) j
  simp_rw [he] at hs
  rw [← sum_mul] at hs
  have hc : ((block {i} a).card:ℝ) = (n:ℝ)^(r-1) := by
    rw [← singleConst hr hn i (a i)]
    simp [block]
  change av {i} z a = _
  rw [avEq,hc,show ∑ b ∈ block {i} a,z b = _ from
    (show ∑ b ∈ block {i} a,z b = ∑ b,if b i = a i then z b else 0 by simp [block,sum_filter]),
    ← hs,show r-1 = r-2+1 by omega,pow_succ]
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold avg
  field_simp

def absent (T : Table r n) (p : Pair r) (a : Word r n) := 1-atPair T p a

theorem missingRow (hr : 3 ≤ r) (hn : 0 < n) (T : Table r n) {δ : ℝ}
    (hf : ∀ i x j,i ≠ j → 1-δ ≤ avg T i x j)
    (p : Pair r) (i : Fin r) (a : Word r n) :
    av {i} (absent T p) a ≤ δ := by
  have hs : supported (positions p) (absent T p) := by
    intro a b hb
    unfold absent
    rw [atSupported T p a b hb]
  have h1 (b : Word r n) : av {p.val.1} (absent T p) b ≤ δ := by
    unfold absent atPair
    rw [avSub,avConst,avRow hr hn T b _ _ p.property.ne]
    linarith [hf _ (b p.val.1) _ p.property.ne]
  by_cases hi : i = p.val.1
  · subst i;exact h1 a
  by_cases hj : i = p.val.2
  · subst i
    unfold absent atPair
    rw [avSub,avConst]
    simp_rw [fun (x y : Fin n) => T.symm p.val.1 x p.val.2 y]
    rw [avRow hr hn T a _ _ p.property.ne.symm]
    linarith [hf _ (a p.val.2) _ p.property.ne.symm]
  rw [avInter hs,show ({i} : Finset (Fin r)) ∩ positions p = ∅ by
    ext k;simp [positions];grind,← tower (empty_subset ({p.val.1} : Finset (Fin r)))]
  exact (avLe _ a (w := fun _ => δ) (fun b _ => h1 b)).trans_eq (avConst _ _ _)

theorem missingPair (hr : 3 ≤ r) (hn : 0 < n) (T : Table r n) {δ : ℝ} (hd : 0 ≤ δ)
    (hf : ∀ i x j,i ≠ j → 1-δ ≤ avg T i x j)
    (p : Pair r) (a : Word r n) (he : atPair T p a = 1) :
    av (positions p) (fun b => ∑ q,absent T q b) a ≤ Fintype.card (Pair r)*(2*δ) := by
  have hh (q : Pair r) : av (positions p) (absent T q) a ≤ 2*δ := by
    have hs : supported (positions q) (absent T q) := by
      intro u v hv
      unfold absent
      rw [atSupported T q u v hv]
    by_cases h : p = q
    · subst q
      rw [avFix _ _ hs,absent,he];linarith
    rw [avSplit q p hs a h]
    have hz : 0 ≤ av ∅ (absent T q) a := by
      rw [← avConst ∅ a 0]
      exact avLe _ _ fun b _ => sub_nonneg.mpr (T.bounds _ _ _ _).2
    linarith [missingRow hr hn T hf q p.val.1 a,missingRow hr hn T hf q p.val.2 a]
  have h := sum_le_sum (s := univ) (fun q _ => hh q)
  simp only [sum_const,card_univ,nsmul_eq_mul,avEq,← mul_sum] at h
  rw [avEq,sum_comm]
  exact h

end Formula
end
end
end Multipartite
