import Mathlib.Data.List.Induction
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/- Expansion of an actual group commutator with multiplicity and length.
   Technical work by ChatGPT/Codex under Willy Nilsson's direction. -/

namespace LeadingBrackets

variable {X G : Type*} [Group G]

def conj (x y : G) := x * y * x⁻¹
def bracket (x y : G) := x * y * x⁻¹ * y⁻¹

structure Data (X G : Type*) [Group G] (c : ℕ) where
  wt : X → ℕ
  val : X → G
  br : X → X → X
  pos : ∀ x, 1 ≤ wt x
  grade : ∀ x y, wt (br x y) = wt x + wt y
  eval_br : ∀ x y, val (br x y) = bracket (val x) (val y)
  vanish : ∀ x, c < wt x → val x = 1

variable {c : ℕ} (D : Data X G c)

def ev (xs : List X) : G := (xs.map D.val).prod

def heavy (i : ℕ) (xs : List X) : Prop := ∀ x ∈ xs, i ≤ D.wt x

def lead (i : ℕ) (xs : List X) : List X :=
  xs.filter fun x => decide (D.wt x = i)

@[simp] theorem ev_nil : ev D [] = 1 := by simp [ev]
@[simp] theorem ev_cons (x : X) (xs : List X) :
    ev D (x :: xs) = D.val x * ev D xs := by simp [ev]
@[simp] theorem ev_append (xs ys : List X) :
    ev D (xs ++ ys) = ev D xs * ev D ys := by simp [ev]
@[simp] theorem heavy_nil (i : ℕ) : heavy D i [] := by simp [heavy]
@[simp] theorem heavy_cons (x : X) (xs : List X) (i : ℕ) :
    heavy D i (x :: xs) ↔ i ≤ D.wt x ∧ heavy D i xs := by simp [heavy]
@[simp] theorem heavy_append (xs ys : List X) (i : ℕ) :
    heavy D i (xs ++ ys) ↔ heavy D i xs ∧ heavy D i ys := by
  simp only [heavy, List.mem_append]
  exact ⟨fun h => ⟨fun x hx => h _ (.inl hx), fun x hx => h _ (.inr hx)⟩,
    fun ⟨h,k⟩ x hx => hx.elim (h x) (k x)⟩
@[simp] theorem lead_nil (i : ℕ) : lead D i [] = [] := by simp [lead]
@[simp] theorem lead_append (xs ys : List X) (i : ℕ) :
    lead D i (xs ++ ys) = lead D i xs ++ lead D i ys := by simp [lead]

theorem pow_step {m r s : ℕ} (h : s < r) :
    (m+1)^s + (m+1)^r ≤ (m+2)^r := by
  cases r with
  | zero => omega
  | succ k =>
    have h₁ := Nat.pow_le_pow_right (show 0 < m+1 by omega) (show s ≤ k by omega)
    have h₂ := Nat.pow_le_pow_left (show m+1 ≤ m+2 by omega) k
    calc
      _ ≤ (m+1)^k + (m+1)^(k+1) := Nat.add_le_add_right h₁ _
      _ = (m+1)^k * (m+2) := by rw [pow_succ]; ring
      _ ≤ (m+2)^k * (m+2) := Nat.mul_le_mul_right _ h₂
      _ = _ := (pow_succ _ _).symm

theorem conjugate_one (xs : List X) :
    ∀ x, ∃ ws, conj (ev D xs) (D.val x) = ev D ws ∧
      heavy D (D.wt x) ws ∧ lead D (D.wt x) ws = [x] ∧
      ws.length ≤ (xs.length + 1) ^ (c - D.wt x) := by
  induction xs using List.reverseRecOn with
  | nil =>
    intro x
    exact ⟨[x], by simp [conj, lead]⟩
  | append_singleton ys y ih =>
    intro x
    obtain ⟨u,eu,hu,lu,bu⟩ := ih x
    have e : conj (ev D (ys ++ [y])) (D.val x) =
        conj (ev D ys) (D.val (D.br y x)) * conj (ev D ys) (D.val x) := by
      rw [ev_append, ev_cons, ev_nil, mul_one, D.eval_br]
      unfold conj bracket
      group
    have hy := D.pos y
    by_cases h : c < D.wt (D.br y x)
    · refine ⟨u,?_,hu,lu,?_⟩
      · rw [e, D.vanish _ h, eu]
        simp [conj]
      · exact bu.trans (Nat.pow_le_pow_left (by simp) _)
    · obtain ⟨v,ev',hv,lv,bv⟩ := ih (D.br y x)
      have hd := D.grade y x
      have hh (z) (hz : z ∈ v) : D.wt x < D.wt z := by
        have := hv z hz
        omega
      refine ⟨v ++ u,?_,?_,?_,?_⟩
      · rw [e, ev', eu, ev_append]
      · exact (heavy_append _ _ _ _).mpr ⟨fun z hz => (hh z hz).le,hu⟩
      · have hv' : lead D (D.wt x) v = [] := List.filter_eq_nil_iff.mpr
          (fun z hz => by simp [(hh z hz).ne'])
        rw [lead_append, hv', lu, List.nil_append]
      · rw [List.length_append, List.length_append, List.length_singleton]
        exact (Nat.add_le_add bv bu).trans (pow_step (by omega))

theorem conjugate_term (p : List X) {L i : ℕ} (hL : p.length ≤ L)
    (x : X) (hw : i ≤ D.wt x) :
    ∃ ws, conj (ev D p) (D.val x) = ev D ws ∧ heavy D i ws ∧
      lead D i ws = lead D i [x] ∧ ws.length ≤ (L+1)^(c-i) := by
  obtain ⟨ws,he,hg,hl,hb⟩ := conjugate_one D p x
  refine ⟨ws,he,(fun z hz => hw.trans (hg z hz)),?_,hb.trans ?_⟩
  · rcases hw.eq_or_lt with rfl | hh
    · simp [hl, show lead D (D.wt x) [x] = [x] by simp [lead]]
    · have h : lead D i ws = [] := List.filter_eq_nil_iff.mpr (fun z hz => by
        simp [(lt_of_lt_of_le hh (hg z hz)).ne'])
      rw [h]
      simp [lead,hh.ne']
  · exact (Nat.pow_le_pow_left (Nat.add_le_add_right hL 1) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega))

theorem conj_list (p xs : List X) (i : ℕ) (h : heavy D i xs) :
    ∃ ws, conj (ev D p) (ev D xs) = ev D ws ∧ heavy D i ws ∧
      lead D i ws = lead D i xs ∧ ws.length ≤ xs.length * (p.length+1)^(c-i) := by
  induction xs with
  | nil => exact ⟨[], by simp [conj]⟩
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := (heavy_cons D _ _ _).mp h
    obtain ⟨us,eu,hu,lu,bu⟩ := conjugate_term D p le_rfl x hx
    obtain ⟨vs,ev',hv,lv,bv⟩ := ih hxs
    refine ⟨us ++ vs,?_,(heavy_append D _ _ _).mpr ⟨hu,hv⟩,?_,?_⟩
    · rw [ev_append, ← eu, ← ev', ev_cons]
      unfold conj
      group
    · rw [lead_append, lu, lv, ← lead_append, List.singleton_append]
    · rw [List.length_append, List.length_cons, Nat.add_mul, one_mul, add_comm]
      exact Nat.add_le_add bv bu

theorem single (x : X) (ys p : List X) (i j L : ℕ) (hx : i ≤ D.wt x)
    (hy : heavy D j ys) (hL : p.length + ys.length ≤ L) :
    ∃ ws, conj (ev D p) (bracket (D.val x) (ev D ys)) = ev D ws ∧
      heavy D (i+j) ws ∧ lead D (i+j) ws =
        (if D.wt x = i then (lead D j ys).map (D.br x) else []) ∧
      ws.length ≤ ys.length * (L+1)^(c-(i+j)) := by
  induction ys generalizing p with
  | nil =>
    refine ⟨[], ?_⟩
    simp [bracket,conj]
  | cons y ys ih =>
    obtain ⟨hy0,hy'⟩ := (heavy_cons D _ _ _).mp hy
    rw [List.length_cons] at hL
    have hg : i+j ≤ D.wt (D.br x y) := by rw [D.grade]; omega
    obtain ⟨us,eu,hu,lu,bu⟩ := conjugate_term D p (L := L) (by omega) _ hg
    obtain ⟨vs,ev',hv,lv,bv⟩ := ih (p ++ [y]) hy' (by simp; omega)
    refine ⟨us ++ vs,?_,(heavy_append D _ _ _).mpr ⟨hu,hv⟩,?_,?_⟩
    · rw [ev_append, ← eu, ← ev', D.eval_br, ev_cons, ev_append, ev_cons, ev_nil, mul_one]
      unfold conj bracket
      group
    · rw [lead_append, lu, lv]
      have hiff : D.wt (D.br x y) = i+j ↔ D.wt x = i ∧ D.wt y = j := by
        rw [D.grade]; omega
      by_cases ex : D.wt x = i <;> by_cases ey : D.wt y = j <;>
        simp [lead,hiff,ex,ey]
    · rw [List.length_append, List.length_cons, Nat.add_mul, one_mul, add_comm]
      exact Nat.add_le_add bv bu

def pairs (xs ys : List X) : List X :=
  xs.reverse.flatMap fun x => ys.map (D.br x)

theorem pairs_cons (x : X) (xs ys : List X) :
    pairs D (x :: xs) ys = pairs D xs ys ++ ys.map (D.br x) := by
  simp [pairs,List.flatMap_append]

theorem bracket_aux (xs ys p : List X) (i j L : ℕ) (hx : heavy D i xs)
    (hy : heavy D j ys) (hL : p.length + xs.length + ys.length ≤ L) :
    ∃ ws, conj (ev D p) (bracket (ev D xs) (ev D ys)) = ev D ws ∧
      heavy D (i+j) ws ∧ lead D (i+j) ws = pairs D (lead D i xs) (lead D j ys) ∧
      ws.length ≤ xs.length * (ys.length * (L+1)^(c-(i+j))) := by
  induction xs generalizing p with
  | nil => exact ⟨[], by simp [bracket,conj,pairs]⟩
  | cons x xs ih =>
    obtain ⟨hx0,hx'⟩ := (heavy_cons D _ _ _).mp hx
    rw [List.length_cons] at hL
    obtain ⟨us,eu,hu,lu,bu⟩ := ih (p ++ [x]) hx' (by simp; omega)
    obtain ⟨vs,ev',hv,lv,bv⟩ := single D x ys p i j L hx0 hy (by omega)
    refine ⟨us ++ vs,?_,(heavy_append D _ _ _).mpr ⟨hu,hv⟩,?_,?_⟩
    · rw [ev_append, ← eu, ← ev', ev_cons, ev_append, ev_cons, ev_nil, mul_one]
      unfold conj bracket
      group
    · rw [lead_append, lu, lv]
      by_cases ex : D.wt x = i <;> simp [lead, pairs_cons, ex]
    · rw [List.length_append, List.length_cons, Nat.add_mul, one_mul]
      exact Nat.add_le_add bu bv

/-- All choices of a leading letter from either input survive exactly once
as formal brackets, even when their evaluated group values coincide. -/
theorem full_statement (xs ys : List X) (i j : ℕ)
    (hx : heavy D i xs) (hy : heavy D j ys) :
    ∃ ws, bracket (ev D xs) (ev D ys) = ev D ws ∧
      heavy D (i+j) ws ∧ lead D (i+j) ws = pairs D (lead D i xs) (lead D j ys) ∧
      ws.length ≤ xs.length * ys.length * (xs.length + ys.length + 1)^(c-(i+j)) := by
  obtain ⟨ws,he,hg,hl,hb⟩ :=
    bracket_aux D xs ys [] i j (xs.length + ys.length) hx hy (by simp)
  refine ⟨ws,?_,hg,hl,?_⟩
  · rw [ev_nil, show ∀ z : G, conj 1 z = z by simp [conj]] at he
    exact he
  · rwa [Nat.mul_assoc]

end LeadingBrackets
