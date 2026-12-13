import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Finset.Lattice.Fold

/-!
A family of matrices and their differences have rank at most k+1.
If the common kernel is zero in dimension at least k+2, the joint
image has dimension at most k times the number of matrices, plus one.
ChatGPT/Codex did the technical work, directed by Willy Nilsson.
-/
namespace RatioRank
open Module LinearMap Finset
open scoped Classical
noncomputable section

variable {K V W I : Type*} [Field K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

omit [FiniteDimensional K W] in
theorem same_ker {Y : Type*} [AddCommGroup Y] [Module K Y]
    {f : V →ₗ[K] W} {g : V →ₗ[K] Y} (le : ker f ≤ ker g)
    (fr : finrank K (LinearMap.range f) ≤ finrank K (LinearMap.range g)) : ker f = ker g := by
  by_contra h
  have t := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le h)
  have := finrank_range_add_finrank_ker f
  have := finrank_range_add_finrank_ker g
  omega

/- This is the intersection step, in a form allowing a larger old image S. -/
variable {k : ℕ}
theorem one_more {f g : V →ₗ[K] W} {S : Submodule K W}
    (fr : finrank K (LinearMap.range f) = k+1)
    (dr : finrank K (LinearMap.range (f - g)) ≤ k+1)
    (diff : ¬ ker f ≤ ker g) (gs : LinearMap.range g ≤ S) :
    finrank K (LinearMap.range f ⊔ S : Submodule K W) ≤ finrank K S + k := by
  have r : LinearMap.range f ⊓ S ≠ (⊥ : Submodule K W) := by
    intro e
    have le : ker (f-g) ≤ ker f := by
      intro x hx
      rw [mem_ker, sub_apply, sub_eq_zero] at hx
      rw [mem_ker]
      have h : f x ∈ (LinearMap.range f ⊓ S : Submodule K W) :=
        ⟨⟨x,rfl⟩, gs ⟨x,hx.symm⟩⟩
      rwa [e,Submodule.mem_bot] at h
    have t := same_ker le (by omega)
    apply diff
    intro x hx
    have h : x ∈ ker (f-g) := t.symm ▸ hx
    rw [mem_ker, sub_apply, sub_eq_zero] at h
    exact mem_ker.mpr (h.symm.trans (mem_ker.mp hx))
  have p := Submodule.one_le_finrank_iff.mpr r
  have q := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range f) S
  omega

omit [FiniteDimensional K V] [FiniteDimensional K W] in
theorem general_count (s : Finset I) (P : I → V →ₗ[K] W)
    (S : Submodule K W)
    (step : ∀ i ∈ s, ∀ T : Submodule K W, S ≤ T →
       finrank K (LinearMap.range (P i) ⊔ T : Submodule K W) ≤ finrank K T + k) :
    finrank K (s.sup (fun i => LinearMap.range (P i)) ⊔ S : Submodule K W) ≤
      finrank K S + k*s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty, bot_sup_eq, card_empty, Nat.mul_zero, Nat.add_zero]
  | @insert a s h ih =>
    rw [sup_insert, sup_assoc, card_insert_of_notMem h,Nat.mul_succ]
    have h₀ := ih (fun i hi => step i (mem_insert_of_mem hi))
    have h₁ := step a (mem_insert_self _ _) (s.sup (fun i => LinearMap.range (P i)) ⊔ S) le_sup_right
    omega

theorem pair_bound (s : Finset I) (P : I → V →ₗ[K] W)
    (r : ∀ i ∈ s, finrank K (LinearMap.range (P i)) ≤ k+1)
    (d : ∀ i ∈ s, ∀ j ∈ s, finrank K (LinearMap.range (P i - P j)) ≤ k+1)
    {i j : I} (hi : i ∈ s) (hj : j ∈ s)
    (ri : finrank K (LinearMap.range (P i)) = k+1) (ne : ¬ ker (P i) ≤ ker (P j)) :
    finrank K (s.sup (fun l => LinearMap.range (P l)) : Submodule K W) ≤ k*s.card + 1 := by
  classical
  have nij : j ≠ i := by
    rintro rfl
    exact ne le_rfl
  let S := LinearMap.range (P i) ⊔ LinearMap.range (P j)
  have rs : finrank K S ≤ 2*k+1 := by
    have h := one_more ri (d i hi j hj) ne le_rfl
    unfold S
    have := r j hj
    omega
  have step (l : I) (hl : l ∈ (s.erase i).erase j) (T : Submodule K W) (st : S ≤ T) :
      finrank K (LinearMap.range (P l) ⊔ T : Submodule K W) ≤ finrank K T + k := by
    have hm : l ∈ s := mem_of_mem_erase (mem_of_mem_erase hl)
    have rl := r l hm
    by_cases h : finrank K (LinearMap.range (P l)) = k+1
    · by_cases k : ker (P l) ≤ ker (P i)
      · have hk : ¬ ker (P l) ≤ ker (P j) := by
          rwa [same_ker k (by omega)]
        exact one_more h (d l hm j hj) hk (le_sup_right.trans st)
      · exact one_more h (d l hm i hi) k (le_sup_left.trans st)
    · have := Submodule.finrank_add_le_finrank_add_finrank (LinearMap.range (P l)) T
      omega
  have c := general_count _ P S step
  have hj' := mem_erase.mpr ⟨nij,hj⟩
  have e : s.sup (fun l => LinearMap.range (P l)) =
      ((s.erase i).erase j).sup (fun l => LinearMap.range (P l)) ⊔ S := by
    unfold S
    calc
      _ = (insert i (insert j ((s.erase i).erase j))).sup (fun l => LinearMap.range (P l)) := by
          rw [insert_erase hj',insert_erase hi]
      _ = _ := by rw [sup_insert,sup_insert,←sup_assoc,sup_comm]
  rw [e]
  have c₁ := card_erase_add_one hi
  have c₂ := card_erase_add_one hj'
  have u := congrArg (fun x => k*x) c₁
  have v := congrArg (fun x => k*x) c₂
  simp only [Nat.mul_succ] at u v
  omega

theorem full_statement (s : Finset I) (P : I → V →ₗ[K] W)
    (r : ∀ i ∈ s, finrank K (LinearMap.range (P i)) ≤ k+1)
    (d : ∀ i ∈ s, ∀ j ∈ s, finrank K (LinearMap.range (P i - P j)) ≤ k+1)
    (dim : k+2 ≤ finrank K V)
    (ker0 : ∀ x : V, (∀ i ∈ s, P i x = 0) → x = 0) :
    finrank K (s.sup (fun i => LinearMap.range (P i)) : Submodule K W) ≤ k*s.card + 1 := by
  classical
  by_cases a : ∀ i ∈ s, finrank K (LinearMap.range (P i)) ≤ k
  · have c := general_count (k:=k) s P ⊥ (by
      intro i hi T _
      have := a i hi
      have := Submodule.finrank_add_le_finrank_add_finrank (LinearMap.range (P i)) T
      omega)
    rw [sup_bot_eq,finrank_bot,zero_add] at c
    exact Nat.le_succ_of_le c
  push Not at a
  obtain ⟨i,hi,h⟩ := a
  have ri : finrank K (LinearMap.range (P i)) = k+1 := by have := r i hi; omega
  have b : ∃ j ∈ s, ¬ ker (P i) ≤ ker (P j) := by
    by_contra! hle
    have z : ker (P i) = ⊥ := by
      apply eq_bot_iff.mpr
      intro x hx
      rw [Submodule.mem_bot]
      exact ker0 x (fun j hj => mem_ker.mp (hle j hj hx))
    have eq := finrank_range_add_finrank_ker (P i)
    rw [z,finrank_bot] at eq
    omega
  obtain ⟨j,hj,b⟩ := b
  exact pair_bound s P r d hi hj ri b

omit [FiniteDimensional K W] in
/-- The second rank step works for every linear map killing the high-rank difference. -/
theorem projection {Z : Type*} [AddCommGroup Z] [Module K Z]
    (f g : V →ₗ[K] W) (p : W →ₗ[K] Z)
    (fr : finrank K (LinearMap.range f) ≤ k+1)
    (gr : finrank K (LinearMap.range g) ≤ k+1)
    (dr : k+2 ≤ finrank K (LinearMap.range (f-g)))
    (pe : p.comp f = p.comp g) :
    finrank K (LinearMap.range (p.comp f)) ≤ k := by
  by_contra! h
  have lf : ker f ≤ ker (p.comp f) := by
    intro x hx
    simp [mem_ker.mp hx]
  have lg : ker g ≤ ker (p.comp f) := by
    rw [pe]
    intro x hx
    simp [mem_ker.mp hx]
  have e₁ : ker f = ker (p.comp f) := same_ker lf (Nat.le_trans fr h)
  have e₂ : ker g = ker (p.comp f) := same_ker lg (Nat.le_trans gr h)
  have e := e₁.trans e₂.symm
  have e' : ker f ≤ ker (f-g) := by
    intro x hx
    have hg : x ∈ ker g := e ▸ hx
    simp [mem_ker.mp hx, mem_ker.mp hg]
  have t := Submodule.finrank_strictMono.monotone e'
  have := finrank_range_add_finrank_ker f
  have := finrank_range_add_finrank_ker (f-g)
  omega
end
end RatioRank
