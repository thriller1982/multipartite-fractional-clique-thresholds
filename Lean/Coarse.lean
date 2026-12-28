module
public import SoftTiles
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

structure Supply (r : ℕ) (C : ℝ) where
  n : ℕ
  pos : 0 < n
  p : ℝ
  cert : Certificate r n p
  bound : ∀ b,|cert.Y b| ≤ C


variable {C : ℝ}

abbrev Channel (r : ℕ) := Bool × Fin r × Fin r

def tracks (A : Supply r C) (q : Channel r) (a b : Fin A.n) :=
  if q.1 then (moveTable A.cert (show (1:ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one,le_rfl⟩)).val
    q.2.1 a q.2.2 b else A.cert.X.val q.2.1 a q.2.2 b

theorem tracksBound (A : Supply r C) (P : Cuts (Fin A.n)) :
    0 ≤ powerSum P (tracks A) ∧ powerSum P (tracks A) ≤ Fintype.card (Channel r) := by
  let _ : NeZero A.n := ⟨A.pos.ne'⟩
  have h (q a b) : |tracks A q a b| ≤ 1 := by
    have hh : 0 ≤ tracks A q a b ∧ tracks A q a b ≤ 1 := by
      unfold tracks
      split
      · exact (moveTable A.cert _).bounds _ _ _ _
      exact A.cert.X.bounds _ _ _ _
    rw [abs_of_nonneg hh.1];exact hh.2
  simpa using powerBounds h P

def coarsePlan (r : ℕ) (C d : ℝ) (k : ℕ) := ∀ l : ℕ,∀ p : ℝ,p < threshold r →
    ∃ A : Supply r C,p ≤ A.p ∧ ∃ P : Cuts (Fin A.n),P.card ≤ k ∧
      ∀ Q : Cuts (Fin A.n),P ⊆ Q → Q.card ≤ P.card+l →
        powerSum Q (tracks A)-powerSum P (tracks A) ≤ d

theorem coarseExists (ha : ∀ p : ℝ,p < threshold r → ∃ A : Supply r C,p ≤ A.p)
    {d : ℝ} (hd : 0 < d) : ∃ k : ℕ,coarsePlan r C d k := by
  by_contra! hh
  have hstep (j : ℕ) : ∃ k : ℕ,∃ p : ℝ,p < threshold r ∧ ∀ A : Supply r C,p ≤ A.p →
      ∃ P : Cuts (Fin A.n),P.card ≤ k ∧ (j:ℝ)*d ≤ powerSum P (tracks A) := by
    induction j with
    | zero =>
      refine ⟨0,threshold r-1,by linarith,fun A _ => ⟨∅,by simp,?_⟩⟩
      simpa using (tracksBound A ∅).1
    | succ j ih =>
      obtain ⟨k,p,hp,hk⟩ := ih
      have hn := hh k
      unfold coarsePlan at hn
      push Not at hn
      obtain ⟨l,q,hq,hu⟩ := hn
      refine ⟨k+l,max p q,max_lt hp hq,fun A hA => ?_⟩
      obtain ⟨P,hc,he⟩ := hk A (le_trans (le_max_left _ _) hA)
      obtain ⟨Q,_,hc',he'⟩ := hu A (le_trans (le_max_right _ _) hA) P hc
      exact ⟨Q,by omega,by push_cast;linarith⟩
  obtain ⟨j,hj⟩ := exists_nat_gt ((Fintype.card (Channel r):ℝ)/d)
  obtain ⟨_,p,hp,hk⟩ := hstep j
  obtain ⟨A,hA⟩ := ha p hp
  obtain ⟨P,_,he⟩ := hk A hA
  exact ((div_lt_iff₀ hd).mp hj).not_ge (he.trans (tracksBound A P).2)

theorem supplies (hr : 3 ≤ r) : ∃ C : ℝ,0 ≤ C ∧ ∀ p : ℝ,p < threshold r →
    ∃ A : Supply r C,p ≤ A.p := by
  obtain ⟨C,hc,h⟩ := boundedPrices hr
  refine ⟨C,hc,fun p hp => ?_⟩
  obtain ⟨n,hn,A,hb⟩ := h p hp
  exact ⟨⟨n,hn,p,A,hb⟩,le_rfl⟩

end Sampling
end Sample
namespace Formula

end Formula
end
end
end Multipartite
