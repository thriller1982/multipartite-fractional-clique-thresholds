module
public import Anchors
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula

theorem consistentRows (hr : 3 ≤ r) (hn : 0 < n) {T : Table r n} (ht : Regular T) :
    ∃ (d : Fin r → Fin n → ℝ) (M : ℝ), (∀ i x j,i ≠ j → ∑ y,T.val i x j y = d i x) ∧
      (∀ i, ∑ x,d i x = M) := by
  let _ : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr (by omega)
  choose p hp using fun i : Fin r => exists_ne i
  let d := fun i x => ∑ y,T.val i x (p i) y
  have hd (i x j) (hij : i ≠ j) : ∑ y,T.val i x j y = d i x := by
    have h := ht i x j (p i) hij (hp i).symm
    unfold avg at h
    exact (div_left_inj₀ (by exact_mod_cast hn.ne' : (n:ℝ) ≠ 0)).mp h
  let k : Fin r := ⟨0,by omega⟩
  refine ⟨d,∑ x,d k x,hd,fun i => ?_⟩
  by_cases h : i = k
  · rw [h]
  simp_rw [← fun x => hd i x k h,← fun x => hd k x i (Ne.symm h)]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => T.symm _ _ _ _

def target (T : Table r n) (d : Fin r → Fin n → ℝ) (M : ℝ) (u : J r n) :=
  if changes u = ∅ then M else if h : ∃ i,changes u = {i} then d h.choose (u.val h.choose)
  else if h : ∃ p : Fin r × Fin r, p.1 ≠ p.2 ∧ changes u = {p.1,p.2}
    then T.val h.choose.1 (u.val h.choose.1) h.choose.2 (u.val h.choose.2) else 0

theorem targetOne (T : Table r n) (d : Fin r → Fin n → ℝ) (M : ℝ) (u : J r n)
    (i : Fin r) (h : changes u = {i}) : target T d M u = d i (u.val i) := by
  have h1 : ∃ k,changes u = {k} := ⟨i,h⟩
  have he : h1.choose = i := singleton_injective (h1.choose_spec.symm.trans h)
  unfold target
  rw [ite_eq_right (by simp [h]),dite_eq_left h1,he]

theorem targetTwo (T : Table r n) (d : Fin r → Fin n → ℝ) (M : ℝ) (u : J r n)
    (i j : Fin r) (hij : i ≠ j) (h : changes u = {i,j}) :
    target T d M u = T.val i (u.val i) j (u.val j) := by
  have h1 : ∃ p : Fin r × Fin r,p.1 ≠ p.2 ∧ changes u = {p.1,p.2} :=
    ⟨(i,j),hij,h⟩
  have h2 : ¬ ∃ k,changes u = {k} := by
    rintro ⟨k,hk⟩
    have hh := congrArg Finset.card (hk.symm.trans h)
    simp [hij] at hh
  unfold target
  rw [ite_eq_right (by simp [h]),dite_eq_right h2,dite_eq_left h1]
  obtain ⟨ha,hb⟩ := h1.choose_spec
  have e := hb.symm.trans h
  have hi : i ∈ ({h1.choose.1,h1.choose.2} : Finset (Fin r)) := by rw [e];simp
  have hj : j ∈ ({h1.choose.1,h1.choose.2} : Finset (Fin r)) := by rw [e];simp
  simp only [mem_insert,mem_singleton] at hi hj
  have hs := T.symm i (u.val i) j (u.val j)
  grind

def mask [NeZero n] (a : Word r n) (I : Finset (Fin r)) (h : I.card ≤ 2) : J r n :=
  ⟨fun i => if i ∈ I then a i else 0,by
    refine le_trans (card_le_card ?_) h
    intro i hi
    by_contra he
    simp [he] at hi⟩

theorem zetaMask [NeZero n] (a : Word r n) (I : Finset (Fin r)) (h : I.card ≤ 2)
    (ha : ∀ i ∈ I,a i ≠ 0) (w : J r n → ℝ) :
    changes (mask a I h) = I ∧ zeta w (mask a I h) =
      ∑ v : J r n, if ∀ i ∈ I,v.val i = a i then w v else 0 := by
  have he : changes (mask a I h) = I := by
    ext i
    by_cases hi : i ∈ I
    · simp [changes,mask,hi,ha i hi]
    simp [changes,mask,hi]
  refine ⟨he,?_⟩
  change (∑ v, if agrees (mask a I h) v then w v else 0) = _
  refine sum_congr rfl fun v _ => ?_
  have hh : agrees (mask a I h) v ↔ ∀ i ∈ I,v.val i = a i := by
    unfold agrees
    rw [he]
    refine forall_congr' fun i => forall_congr' fun hi => ?_
    simp [mask,hi]
  simp only [hh]

theorem zeroEntry {f g : Fin n → ℝ} [NeZero n] (hs : ∑ x,f x = ∑ x,g x)
    (h : ∀ x,x ≠ 0 → f x = g x) (x : Fin n) : f x = g x := by
  by_cases hx : x = 0
  · subst x
    have hh := sum_congr (s₁ := univ.erase 0) rfl (fun i hi => h i (mem_erase.mp hi).1)
    rw [← add_sum_erase _ f (mem_univ 0),← add_sum_erase _ g (mem_univ 0),hh] at hs
    exact add_right_cancel hs
  exact h x hx

def marginalJ (w : J r n → ℝ) (i : Fin r) (x : Fin n) (j : Fin r) (y : Fin n) :=
  ∑ v : J r n,if v.val i = x ∧ v.val j = y then w v else 0

theorem signedJ (hr : 3 ≤ r) (hn : 0 < n) {T : Table r n} (ht : Regular T) :
    ∃ w : J r n → ℝ,∀ i x j y,i ≠ j → marginalJ w i x j y = T.val i x j y := by
  let _ : NeZero n := ⟨hn.ne'⟩
  obtain ⟨d,M,hd,hM⟩ := consistentRows hr hn ht
  obtain ⟨w,hw⟩ := zetaOnto r n (target T d M)
  have ht0 : ∑ v,w v = M := by
    obtain ⟨he,hv⟩ := zetaMask (0 : Word r n) ∅ (by simp) (by simp) w
    rw [hw] at hv
    simpa [target,he] using hv.symm
  have hs (i : Fin r) (x : Fin n) : (∑ v : J r n,if v.val i = x then w v else 0) = d i x := by
    refine zeroEntry (f := fun y => ∑ v : J r n,if v.val i = y then w v else 0) (g := d i) ?_ ?_ x
    · rw [sum_comm,hM]
      simpa using ht0
    intro y hy
    obtain ⟨he,hv⟩ := zetaMask (fun _ : Fin r => y) {i} (by simp) (by simp [hy]) w
    rw [hw,targetOne _ _ _ _ i he] at hv
    simpa [mask] using hv.symm
  have hsum (i x j) (hij : i ≠ j) : ∑ y,marginalJ w i x j y = ∑ y,T.val i x j y := by
    unfold marginalJ
    rw [sum_comm,hd _ _ _ hij]
    simpa [ite_and] using hs i x
  have hp (i : Fin r) (x : Fin n) (j : Fin r) (y : Fin n) (hij : i ≠ j) (hx : x ≠ 0) :
      marginalJ w i x j y = T.val i x j y := by
    refine zeroEntry (hsum i x j hij) ?_ y
    intro z hz
    let a : Word r n := fun k => if k = i then x else z
    have ha : ∀ k ∈ ({i,j} : Finset (Fin r)),a k ≠ 0 := by
      intro k _
      unfold a;split <;> assumption
    obtain ⟨he,hv⟩ := zetaMask a {i,j} (le_trans (card_insert_le _ _) (by simp)) ha w
    rw [hw,targetTwo _ _ _ _ i j hij he] at hv
    simpa [mask,a,hij.symm,marginalJ] using hv.symm
  refine ⟨w,fun i x j y hij => ?_⟩
  have he : marginalJ w i x j y = marginalJ w j y i x := by simp [marginalJ,and_comm]
  rw [he,T.symm]
  refine zeroEntry (hsum j y i hij.symm) ?_ x
  intro z hz
  rw [show marginalJ w j y i z = marginalJ w i z j y by simp [marginalJ,and_comm],
    hp i z j y hij hz,T.symm]

end Formula
end
end
end Multipartite
