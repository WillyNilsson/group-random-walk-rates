import LeadingBrackets

namespace LeadingBrackets

variable {X G : Type*} [Group G] {c : ℕ} (D : Data X G c)

/-- Leaves stand for lists conjugated by arbitrary further lists.
Repetition in the input is allowed. -/
inductive Tree (X : Type*) where
  | input (outer body : List X)
  | fork (left right : Tree X)

def leaves : Tree X → ℕ
  | .input _ _ => 1
  | .fork a b => leaves a + leaves b

def proper : Tree X → Prop
  | .input _ xs => ∀ x ∈ xs, D.wt x = 1
  | .fork a b => proper a ∧ proper b

def evaluate : Tree X → G
  | .input p xs => conj (ev D p) (ev D xs)
  | .fork a b => bracket (evaluate a) (evaluate b)

def choices : Tree X → List X
  | .input _ xs => xs
  | .fork a b => pairs D (choices a) (choices b)

def budget (c : ℕ) : Tree X → ℕ
  | .input p xs => xs.length * (p.length+1)^(c-1)
  | .fork a b => budget c a * budget c b *
        (budget c a + budget c b + 1)^(c-(leaves a + leaves b))

theorem expansion (t : Tree X) (h : proper D t) :
    ∃ ws, evaluate D t = ev D ws ∧ heavy D (leaves t) ws ∧
      lead D (leaves t) ws = choices D t ∧ ws.length ≤ budget c t := by
  induction t with
  | input p xs =>
    obtain ⟨ws,he,hg,hl,hb⟩ := conj_list D p xs 1 (fun x _ => D.pos x)
    refine ⟨ws,he,hg,?_,hb⟩
    change lead D 1 ws = xs
    rw [hl]
    exact List.filter_eq_self.mpr fun x hx => decide_eq_true (h x hx)
  | fork a b ha hb =>
    obtain ⟨u,eu,hu,lu,bu⟩ := ha h.1
    obtain ⟨v,ev',hv,lv,bv⟩ := hb h.2
    obtain ⟨w,ew,hw,lw,bw⟩ := full_statement D u v _ _ hu hv
    refine ⟨w,?_,hw,?_,bw.trans ?_⟩
    · rw [evaluate,eu,ev',ew]
    · rw [leaves,choices,lw,lu,lv]
    · rw [budget]
      exact Nat.mul_le_mul (Nat.mul_le_mul bu bv)
        (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add bu bv) 1) _)

variable (k : ℕ) (top : X → Bool)
  (hc : ∀ x, D.wt x = k → top x = true → ∀ g, Commute (D.val x) g)
  (hh : ∀ x, k < D.wt x → top x = true → D.val x = 1)

include hc in
theorem commute_retained (xs : List X) (g : G) :
    Commute (ev D ((lead D k xs).filter top)) g := by
  suffices aux : ∀ ys, (∀ y ∈ ys, D.wt y = k ∧ top y = true) → Commute (ev D ys) g by
    refine aux _ ?_
    intro y hy
    obtain ⟨hm,ht⟩ := List.mem_filter.mp hy
    exact ⟨of_decide_eq_true (List.mem_filter.mp hm).2,ht⟩
  intro ys
  induction ys with
  | nil => simp
  | cons y ys ih =>
    intro h
    obtain ⟨h₁,h₂⟩ := h _ (List.mem_cons_self ..)
    rw [ev_cons]
    exact (hc _ h₁ h₂ g).mul_left (ih fun z hz => h _ (List.mem_cons_of_mem _ hz))

include hc hh in
theorem peel (xs : List X) (hw : heavy D k xs) :
    ev D xs = ev D ((lead D k xs).filter top) * ev D (xs.filter fun x => !(top x)) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := (heavy_cons D _ _ _).mp hw
    have H := ih hxs
    rw [ev_cons, H]
    by_cases h : top x = true
    · rcases hx.eq_or_lt with hd | hd
      · simp [lead, hd.symm, h, mul_assoc]
      · simp [lead, hd.ne', h, hh _ hd h]
    · have he := (commute_retained D k top hc xs (D.val x)).symm.eq
      by_cases hg : D.wt x = k <;>
        simp [lead,h,hg,← mul_assoc] <;> simpa [lead] using he

include hc hh in
/-- The factor retained from a whole bracket tree is exactly the product
on maximal leading choices, with duplicates. All remaining letters have
at least the original weight, strictly lower priority, and a uniform budget. -/
theorem residual (t : Tree X) (h : proper D t) (hk : k = leaves t) :
    ∃ rs, evaluate D t = ev D ((choices D t).filter top) * ev D rs ∧
      heavy D k rs ∧ (∀ x ∈ rs, top x = false) ∧ rs.length ≤ budget c t := by
  subst k
  obtain ⟨ws,he,hw,hl,hb⟩ := expansion D t h
  refine ⟨ws.filter (fun x => !(top x)),?_,?_,?_,(List.length_filter_le _ _).trans hb⟩
  · rw [he, ← hl, peel D (leaves t) top hc hh ws hw]
  · exact fun x hx => hw _ (List.mem_filter.mp hx).1
  · intro x hx
    simpa using (List.mem_filter.mp hx).2

end LeadingBrackets
