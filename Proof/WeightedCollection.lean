import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.List.Basic

/- A quantitative collection inequality. Technical work by ChatGPT/Codex.
   The research project was directed by Willy Nilsson. -/

namespace WeightedCollection
noncomputable section

open Real

variable {X G : Type*} [Monoid G]

structure Alphabet (X G : Type*) [Monoid G] (T : ℕ) where
  val : X → G
  wt : X → ℕ
  key : X → ℕ
  pos : ∀ x, 1 ≤ wt x
  bound : ∀ x, key x < T
  cross : ∀ x y, val x * val y = val y * val x ∨
    ∃ z, wt x + wt y ≤ wt z ∧ key x < key z ∧ val x * val y = val y * val z * val x

variable {T : ℕ} (A : Alphabet X G T)

def ev (xs : List X) : G := (xs.map A.val).prod

def charge (b : ℝ) (x : X) := (b⁻¹) ^ A.wt x

def mass (b : ℝ) (xs : List X) : ℝ :=
  (xs.map (charge A b)).sum

@[simp] theorem ev_nil : ev A [] = 1 := by simp [ev]
@[simp] theorem ev_cons (x : X) (xs : List X) :
    ev A (x :: xs) = A.val x * ev A xs := by simp [ev]
theorem ev_append (xs ys : List X) :
    ev A (xs ++ ys) = ev A xs * ev A ys := by simp [ev]
@[simp] theorem mass_nil (b : ℝ) : mass A b [] = 0 := by simp [mass]
@[simp] theorem mass_cons (b : ℝ) (x : X) (xs : List X) :
    mass A b (x :: xs) = charge A b x + mass A b xs := by simp [mass]
theorem mass_append (b : ℝ) (xs ys : List X) :
    mass A b (xs ++ ys) = mass A b xs + mass A b ys := by simp [mass]

variable {b : ℝ} (hb : 1 ≤ b)

include hb

theorem charge_nn (x : X) : 0 ≤ charge A b x :=
  pow_nonneg (inv_nonneg.mpr (le_trans zero_le_one hb)) _

theorem mass_nn (xs : List X) : 0 ≤ mass A b xs := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [mass_cons]; exact add_nonneg (charge_nn A hb _) ih

theorem charge_cross {x y z : X} (hz : A.wt x + A.wt y ≤ A.wt z) :
    charge A b z ≤ charge A b x * charge A b y := by
  unfold charge
  rw [← pow_add]
  exact pow_le_pow_of_le_one (inv_nonneg.mpr (le_trans zero_le_one hb))
    (inv_le_one_of_one_le₀ hb) hz

theorem charge_scale (x : X) :
    charge A (b * exp 1) x ≤ charge A b x * (exp 1)⁻¹ := by
  unfold charge
  rw [mul_inv, mul_pow]
  apply mul_le_mul_of_nonneg_left _ (charge_nn A hb _)
  have he : 1 ≤ exp 1 := one_le_exp (by norm_num)
  simpa only [pow_one] using pow_le_pow_of_le_one
    (inv_nonneg.mpr (exp_pos 1).le) (inv_le_one_of_one_le₀ he) (A.pos x)

theorem mass_scale (xs : List X) :
    mass A (b * exp 1) xs ≤ mass A b xs * (exp 1)⁻¹ := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [mass_cons, mass_cons, add_mul]
    exact add_le_add (charge_scale A hb _) ih

/-- Move a letter across an entire list. Corrections can increase its
total mass by at most the exponential of the mass it crosses. -/
theorem move (ys : List X) (s : ℕ) :
    ∀ x, s ≤ A.key x → ∃ ws, A.val x * ev A ys = ev A ys * ev A ws ∧
      (∀ z ∈ ws, s ≤ A.key z) ∧ mass A b ws ≤ charge A b x * exp (mass A b ys) := by
  induction ys with
  | nil =>
    intro x hx
    exact ⟨[x], by simp, by simp [hx], by simp⟩
  | cons y ys ih =>
    intro x hx
    obtain ⟨u,hu,ku,mu⟩ := ih x hx
    rcases A.cross x y with hxy | ⟨z,hz,hk,hxy⟩
    · refine ⟨u,?_,ku,mu.trans ?_⟩
      · rw [ev_cons, ← mul_assoc, hxy, mul_assoc, hu, mul_assoc]
      · rw [mass_cons]
        exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
          (le_add_of_nonneg_left (charge_nn A hb _))) (charge_nn A hb _)
    · obtain ⟨v,hv,kv,mv⟩ := ih z (le_trans hx hk.le)
      refine ⟨v ++ u,?_,?_,?_⟩
      · rw [ev_cons, ev_append, ← mul_assoc, hxy, mul_assoc, hu]
        simp only [mul_assoc]
        rw [← mul_assoc (A.val z), hv, mul_assoc]
      · intro w hw
        exact (List.mem_append.mp hw).elim (kv _) (ku _)
      · rw [mass_append, mass_cons, exp_add]
        have h1 := mul_le_mul_of_nonneg_right (charge_cross A hb hz) (exp_pos (mass A b ys)).le
        refine (add_le_add (mv.trans h1) mu).trans ?_
        calc
          _ = charge A b x * ((charge A b y + 1) * exp (mass A b ys)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (add_one_le_exp _) (exp_pos _).le) (charge_nn A hb x)

/-- Extract the block of key s. The sum of the two new masses is controlled
by the original mass and only the extracted block enters the exponent. -/
theorem extract (xs : List X) (s : ℕ) (h : ∀ x ∈ xs, s ≤ A.key x) :
    ∃ ys zs, ev A xs = ev A ys * ev A zs ∧ (∀ y ∈ ys, A.key y = s) ∧
      (∀ z ∈ zs, s + 1 ≤ A.key z) ∧ mass A b ys ≤ mass A b xs ∧
      mass A b ys + mass A b zs ≤ mass A b xs * exp (mass A b ys) := by
  induction xs with
  | nil => exact ⟨[], [], by simp⟩
  | cons x xs ih =>
    obtain ⟨ys,zs,he,ly,lz,sy,sz⟩ := ih (fun z hz => h _ (List.mem_cons_of_mem _ hz))
    have hx := h x (List.mem_cons_self ..)
    have hnn := charge_nn A hb x
    rcases hx.eq_or_lt with heq | hlt
    · refine ⟨x :: ys,zs,?_,?_,lz,?_,?_⟩
      · rw [ev_cons, ev_cons, he, mul_assoc]
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact heq.symm
        exact ly _ hw
      · rw [mass_cons, mass_cons]
        exact add_le_add le_rfl sy
      · have ho := one_le_exp (mass_nn A hb (x :: ys))
        rw [mass_cons, mass_cons, add_assoc, add_mul]
        apply add_le_add
        · exact le_mul_of_one_le_right hnn ho
        exact sz.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
          (le_add_of_nonneg_left hnn)) (mass_nn A hb _))
    · obtain ⟨ws,hw,key,mw⟩ := move A hb ys (s+1) x hlt
      refine ⟨ys,ws ++ zs,?_,ly,?_,?_,?_⟩
      · rw [ev_cons, he, ← mul_assoc, hw, mul_assoc, ev_append]
      · intro y hy
        exact (List.mem_append.mp hy).elim (key _) (lz _)
      · rw [mass_cons]
        exact sy.trans (le_add_of_nonneg_left hnn)
      · rw [mass_append, mass_cons, add_mul, add_left_comm]
        exact add_le_add mw sz

theorem charge_base (x : X) : charge A b x ≤ b⁻¹ := by
  simpa only [charge, pow_one] using pow_le_pow_of_le_one
    (inv_nonneg.mpr (le_trans zero_le_one hb)) (inv_le_one_of_one_le₀ hb) (A.pos x)

omit hb in
theorem monotone_base {d : ℝ} (hb : 1 ≤ b) (hd : b ≤ d) (xs : List X) :
    mass A d xs ≤ mass A b xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [mass_cons, mass_cons]
    have hpos : 0 < b := lt_of_lt_of_le zero_lt_one hb
    exact add_le_add (pow_le_pow_left₀ (inv_nonneg.mpr (le_trans hpos.le hd))
      (by simpa only [one_div] using one_div_le_one_div_of_le hpos hd) _) ih

theorem base_estimate (xs : List X) : mass A b xs ≤ xs.length * b⁻¹ := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [mass_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    exact add_le_add ih (charge_base A hb _)

omit hb in
theorem sort_aux (k : ℕ) {s : ℕ} (ht : s+k = T) {b : ℝ} (hb : 1 ≤ b)
    (xs : List X) (h : ∀ x ∈ xs, s ≤ A.key x) (h0 : mass A b xs ≤ 1) :
    ∃ ys, ev A xs = ev A ys ∧ ys.Pairwise (fun i j => A.key i ≤ A.key j) ∧
      (∀ y ∈ ys, s ≤ A.key y) ∧ mass A (b * exp 1 ^ k) ys ≤ mass A b xs := by
  induction k generalizing s b xs with
  | zero =>
    have hn : xs = [] := by
      by_contra he
      obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ he
      have := A.bound x
      have := h x hx
      omega
    exact ⟨[], by simp [hn]⟩
  | succ k ih =>
    obtain ⟨us,vs,he,hu,hv,hm,htot⟩ := extract A hb xs s h
    have he1 : 1 ≤ exp 1 := one_le_exp (by norm_num)
    have h1 := one_le_mul_of_one_le_of_one_le hb he1
    have h2 : mass A (b * exp 1) us + mass A (b * exp 1) vs ≤ mass A b xs := by
      rw [← mass_append]
      refine (mass_scale A hb _).trans ?_
      rw [mass_append]
      have h3 := htot.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (hm.trans h0))
        (mass_nn A hb _))
      simpa only [mul_assoc, mul_inv_cancel₀ (exp_pos (1 : ℝ)).ne', mul_one] using
        mul_le_mul_of_nonneg_right h3 (inv_nonneg.mpr (exp_pos 1).le)
    have hs := (le_add_of_nonneg_left (mass_nn A h1 us)).trans (h2.trans h0)
    obtain ⟨ws,ew,pw,kw,mw⟩ := ih (s := s+1) (by omega) h1 vs hv hs
    refine ⟨us ++ ws,?_,?_,?_,?_⟩
    · rw [ev_append, he, ew]
    · refine List.pairwise_append.mpr ⟨?_,pw,?_⟩
      · suffices aux : ∀ l : List X, (∀ x ∈ l, A.key x = s) →
            l.Pairwise (fun i j => A.key i ≤ A.key j) from aux us hu
        intro l
        induction l with
        | nil => simp
        | cons a l ih =>
          intro h
          have hd (z) (hz : z ∈ l) := h z (List.mem_cons_of_mem _ hz)
          exact List.pairwise_cons.mpr ⟨fun z hz => le_of_eq
            ((h a (List.mem_cons_self ..)).trans (hd z hz).symm), ih hd⟩
      · intro x hx y hy
        rw [hu x hx]
        exact le_trans (Nat.le_succ _) (kw y hy)
    · intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact (hu y hy).symm.le
      exact le_trans (Nat.le_succ _) (kw y hy)
    · rw [pow_succ', ← mul_assoc, mass_append]
      refine (add_le_add ?_ mw).trans h2
      exact monotone_base A h1 (le_mul_of_one_le_right (zero_le_one.trans h1)
        (one_le_pow₀ he1)) us

def count (j : ℕ) (xs : List X) : ℕ :=
  (xs.filter fun x => decide (A.wt x ≤ j)).length

theorem mass_count (xs : List X) (j : ℕ) :
    (count A j xs : ℝ) * (b⁻¹)^j ≤ mass A b xs := by
  induction xs with
  | nil => simp [count]
  | cons x xs ih =>
    rw [mass_cons]
    by_cases h : A.wt x ≤ j
    · have h1 : count A j (x :: xs) = count A j xs + 1 := by simp [count, h]
      rw [h1, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
      exact add_le_add (pow_le_pow_of_le_one (inv_nonneg.mpr (le_trans zero_le_one hb))
        (inv_le_one_of_one_le₀ hb) h) ih
    · have h1 : count A j (x :: xs) = count A j xs := by simp [count,h]
      rw [h1]
      exact ih.trans (le_add_of_nonneg_left (charge_nn A hb _))

omit hb in
/-- One sorted output word works for *every* cutoff j simultaneously. -/
theorem full_statement (xs : List X) :
    ∃ ys, ev A xs = ev A ys ∧ ys.Pairwise (fun i j => A.key i ≤ A.key j) ∧
      ∀ j : ℕ, (count A j ys : ℝ) ≤ ((xs.length + 1 : ℝ) * exp 1 ^ T)^j := by
  let b := (xs.length : ℝ) + 1
  have hb : 1 ≤ b := by unfold b; simp
  have h0 : mass A b xs ≤ 1 := by
    refine (base_estimate A hb xs).trans ?_
    have hp : 0 < b := lt_of_lt_of_le zero_lt_one hb
    calc
      _ ≤ b * b⁻¹ := mul_le_mul_of_nonneg_right (by unfold b; simp)
          (inv_nonneg.mpr hp.le)
      _ = 1 := mul_inv_cancel₀ hp.ne'
  obtain ⟨ys,he,hs,_,hm⟩ :=
    sort_aux A T (s := 0) (by simp) hb xs (fun _ _ => Nat.zero_le _) h0
  refine ⟨ys,he,hs,fun j => ?_⟩
  have hd := one_le_mul_of_one_le_of_one_le hb
    (one_le_pow₀ (one_le_exp (show (0 : ℝ) ≤ 1 by norm_num)) (n := T))
  have h1 := (mass_count A hd ys j).trans (hm.trans h0)
  rw [inv_pow, ← div_eq_mul_inv] at h1
  exact (div_le_one (pow_pos (lt_of_lt_of_le zero_lt_one hd) _)).mp h1

end
end WeightedCollection
