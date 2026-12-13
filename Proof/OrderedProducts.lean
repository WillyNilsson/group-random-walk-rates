import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/- Ordered digit products and small boundary.
   Technical work by ChatGPT/Codex. Directed by Willy Nilsson.
   Lists retain multiplicity, and the group need not be commutative. -/
namespace OrderedProducts
open Real
noncomputable section

def total {α : Type*} : List α → (α → ℝ) → ℝ
  | [], _ => 0
  | x :: xs, f => f x + total xs f

variable {α β : Type*}

theorem total_map (d : List α) (h : α → β) (f : β → ℝ) :
    total (d.map h) f = total d (fun x => f (h x)) := by
  induction d with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, total, ih]

theorem total_le (d : List α) {f g : α → ℝ} (h : ∀ a ∈ d, f a ≤ g a) :
    total d f ≤ total d g := by
  induction d with
  | nil => simp [total]
  | cons x xs ih =>
    rw [total, total]
    exact add_le_add (h x (by simp)) (ih fun a ha => h a (by simp [ha]))

theorem total_nn (d : List α) {f : α → ℝ} (h : ∀ a, 0 ≤ f a) :
    0 ≤ total d f := by
  induction d with
  | nil => simp [total]
  | cons x xs ih => exact add_nonneg (h x) ih

theorem total_const (d : List α) (r : ℝ) :
    total d (fun _ => r) = (d.length : ℝ) * r := by
  induction d with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, ih, List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

theorem total_aff (d : List α) (f : α → ℝ) (r t : ℝ) :
    total d (fun x => r + t * f x) = (d.length : ℝ) * r + t * total d f := by
  induction d with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, ih, List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

theorem sum_total (F : Finset β) (d : List α) (f : β → α → ℝ) :
    (∑ x ∈ F, total d (f x)) = total d (fun a => ∑ x ∈ F, f x a) := by
  induction d with
  | nil => simp [total]
  | cons x xs ih => simp only [total, Finset.sum_add_distrib, ih]

variable {G : Type*} [Group G] [DecidableEq G]

def width (d : List G) : ℝ := d.length + (1 : ℝ)

def step (d : List G) (f : G → ℝ) (x : G) : ℝ :=
  f x + total d (fun g => f (x*g))

def gain (F : Finset G) (f : G → ℝ) (m : ℝ) (x g : G) : ℝ :=
  if x*g ∈ F then log m + log (f (x*g)) - log (f x) else 0

def potential (F : Finset G) (f : G → ℝ) : ℝ :=
  ∑ x ∈ F, log (f x)

omit [Group G] [DecidableEq G] in
theorem width_pos (d : List G) : 0 < width d := by
  unfold width
  positivity

theorem row (F : Finset G) (d : List G) (f : G → ℝ)
    (fnn : ∀ y, 0 ≤ f y) (fp : ∀ y ∈ F, 0 < f y)
    (x : G) (hx : x ∈ F) :
    total d (gain F f (width d) x) ≤ width d * (log (step d f x) - log (f x)) := by
  set m := width d
  set z := step d f x
  have hm : 0 < m := width_pos d
  have hf : 0 < f x := fp x hx
  have hz : 0 < z := add_pos_of_pos_of_nonneg hf (total_nn d (fun y => fnn (x*y)))
  let t := log z - log (f x) - 1 + f x / z
  have ht : 0 ≤ t := by
    have q := log_le_sub_one_of_pos (div_pos hf hz)
    rw [log_div hf.ne' hz.ne'] at q
    unfold t
    linarith
  have all : ∀ g ∈ d, gain F f m x g ≤ t + (m/z) * f (x*g) := by
    intro g _
    unfold gain
    split_ifs with h
    · have ha := fp (x*g) h
      have q := log_le_sub_one_of_pos (div_pos (mul_pos hm ha) hz)
      rw [log_div (mul_pos hm ha).ne' hz.ne', log_mul hm.ne' ha.ne'] at q
      rw [div_mul_eq_mul_div]
      unfold t
      linarith [div_pos hf hz]
    · exact add_nonneg ht (mul_nonneg (div_pos hm hz).le (fnn _))
  refine le_trans (total_le d all) ?_
  rw [total_aff d (fun g => f (x*g))]
  have hl : (d.length : ℝ) ≤ m := by unfold m width; linarith
  apply le_trans (add_le_add_left (mul_le_mul_of_nonneg_right hl ht) _)
  have he : total d (fun g => f (x*g)) = z - f x := by unfold z step; ring
  rw [he]
  unfold t
  apply le_of_eq
  field_simp
  ring


def overlap (F : Finset G) (g : G) : Finset G :=
  F.filter fun x => x * g ∈ F

theorem mem_overlap {F : Finset G} {x g : G} :
    x ∈ overlap F g ↔ x ∈ F ∧ x*g ∈ F := Finset.mem_filter

theorem reverse_overlap {α : Type*} [AddCommMonoid α] (F : Finset G) (g : G)
    (f : G → α) :
    (∑ y ∈ overlap F g⁻¹, f y) = ∑ x ∈ overlap F g, f (x*g) := by
  symm
  apply Finset.sum_bij (fun x _ => x*g)
  · intro x hx
    rw [mem_overlap] at hx ⊢
    exact ⟨hx.2, by simpa using hx.1⟩
  · intro x _ y _ h
    exact mul_right_cancel h
  · intro y hy
    rw [mem_overlap] at hy
    exact ⟨y*g⁻¹, mem_overlap.mpr ⟨hy.2, by simpa using hy.1⟩, by simp⟩
  · intros; rfl

theorem pair_gain (F : Finset G) (f : G → ℝ) (m : ℝ) (g : G) :
    (∑ x ∈ F, gain F f m x g) + (∑ x ∈ F, gain F f m x g⁻¹)
        = (overlap F g).card * (2 * log m) := by
  have he (h : G) : (∑ x ∈ F, gain F f m x h) =
      ∑ x ∈ overlap F h, (log m + log (f (x*h)) - log (f x)) := by
    simp only [gain, overlap, Finset.sum_filter]
  rw [he, he, reverse_overlap, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _x ∈ overlap F g, (2 * log m) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [mul_inv_cancel_right]
      ring
    _ = _ := by simp

theorem block (F : Finset G) (f : G → ℝ) (d : List G)
    (fnn : ∀ y, 0 ≤ f y) (fp : ∀ y ∈ F, 0 < f y) :
    total d (fun g => ∑ x ∈ F, gain F f (width d) x g) ≤
       width d * (potential F (step d f) - potential F f) := by
  rw [← sum_total F d (gain F f (width d))]
  have h := Finset.sum_le_sum (s := F) (row F d f fnn fp)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib] at h
  exact h

theorem total_add {A : Type*} (d : List A) (f g : A → ℝ) :
    total d f + total d g = total d (fun x => f x + g x) := by
  induction d with
  | nil => simp [total]
  | cons x xs ih => simp only [total, ← ih]; ring

/-- Average logarithmic improvement, including nonuniform overlap.
    One sign works simultaneously for the whole list. -/
theorem select_sign (F : Finset G) (f : G → ℝ) (d : List G)
    (fnn : ∀ y, 0 ≤ f y) (fp : ∀ y ∈ F, 0 < f y) :
    ∃ c : List G, (c = d ∨ c = d.map Inv.inv) ∧
        potential F f + total d (fun g => (overlap F g).card * log (width d)) / width d ≤
          potential F (step c f) := by
  have a := block F f d fnn fp
  have b := block F f (d.map Inv.inv) fnn fp
  have hw : width (d.map Inv.inv) = width d := by simp [width]
  rw [hw, total_map] at b
  have e := add_le_add a b
  rw [total_add] at e
  have he (l : List G) :
      total l (fun g => (∑ x ∈ F, gain F f (width d) x g) +
                          ∑ x ∈ F, gain F f (width d) x g⁻¹) =
        2 * total l (fun g => (overlap F g).card * log (width d)) := by
    induction l with
    | nil => simp [total]
    | cons x xs ih => simp only [total, pair_gain] at ih ⊢; rw [ih]; ring
  rw [he d] at e
  by_cases h : potential F (step d f) ≤ potential F (step (d.map Inv.inv) f)
  · refine ⟨_, Or.inr rfl, ?_⟩
    rw [← le_sub_iff_add_le', div_le_iff₀ (width_pos d)]
    nlinarith [mul_le_mul_of_nonneg_left h (width_pos d).le]
  · refine ⟨_, Or.inl rfl, ?_⟩
    rw [← le_sub_iff_add_le', div_le_iff₀ (width_pos d)]
    nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge h) (width_pos d).le]


/-- Every inner list contains only the labelled nonzero choices.
    A further digit zero, giving the identity, is always available. -/
def paths : List (List G) → G → ℝ
  | [], y => if y = 1 then 1 else 0
  | d :: w, y => paths w y + total d (fun g => paths w (g⁻¹*y))

def visits (F : Finset G) (w : List (List G)) (x : G) : ℝ :=
  ∑ y ∈ F, paths w (x⁻¹*y)

theorem visits_nil (F : Finset G) (x : G) :
    visits F [] x = if x ∈ F then 1 else 0 := by
  simp [visits, paths, inv_mul_eq_one]

theorem visits_cons (F : Finset G) (d : List G) (w : List (List G)) :
    visits F (d :: w) = step d (visits F w) := by
  funext x
  simp only [visits, paths, Finset.sum_add_distrib, step, mul_inv_rev, mul_assoc]
  rw [sum_total F d (fun y g => paths w (g⁻¹ * (x⁻¹ * y)))]

theorem visits_pos (F : Finset G) (w : List (List G)) :
    (∀ y, 0 ≤ visits F w y) ∧ (∀ y ∈ F, 0 < visits F w y) := by
  induction w with
  | nil =>
    simp only [visits_nil]
    constructor
    · intro y; split <;> norm_num
    · intro y hy; simp [hy]
  | cons d w ih =>
    rw [visits_cons]
    constructor
    · intro x
      exact add_nonneg (ih.1 x) (total_nn d (fun a => ih.1 (x*a)))
    · intro x hx
      exact add_pos_of_pos_of_nonneg (ih.2 x hx) (total_nn d (fun a => ih.1 (x*a)))

def signed : List (List G) → List (List G) → Prop
  | [], [] => True
  | d :: ds, c :: cs => (c = d ∨ c = d.map Inv.inv) ∧ signed ds cs
  | _, _ => False

def credit (F : Finset G) : List (List G) → ℝ
  | [] => 0
  | d :: ds => total d (fun g => (overlap F g).card * log (width d)) / width d + credit F ds

theorem reach (F : Finset G) (ds : List (List G)) :
    ∃ cs : List (List G), signed ds cs ∧ credit F ds ≤ potential F (visits F cs) := by
  induction ds with
  | nil =>
    refine ⟨[], trivial, ?_⟩
    rw [credit, potential]
    apply Finset.sum_nonneg
    intro x hx
    simp [visits_nil, hx]
  | cons d ds ih =>
    obtain ⟨cs,hcs,hd⟩ := ih
    obtain ⟨c,hc,h⟩ := select_sign F (visits F cs) d (visits_pos F cs).1 (visits_pos F cs).2
    refine ⟨c :: cs, ⟨hc,hcs⟩, ?_⟩
    rw [credit, visits_cons]
    linarith

/-- Overlap-sensitive lower bound. E may be a noninteger upper bound. -/
theorem ordered_products (F : Finset G) (hF : F.Nonempty) (ds : List (List G))
    {E : ℝ} (hE : 0 < E)
    (fibres : ∀ cs : List (List G), signed ds cs → ∀ y, paths cs y ≤ E) :
    credit F ds ≤ (F.card : ℝ) * (log (F.card : ℝ) + log E) := by
  obtain ⟨cs,hcs,h⟩ := reach F ds
  have hc : 0 < (F.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hF
  apply le_trans h
  rw [← log_mul hc.ne' hE.ne']
  have hu (x : G) : visits F cs x ≤ (F.card : ℝ)*E := by
    calc
      _ ≤ ∑ _y ∈ F, E := Finset.sum_le_sum (fun y _ => fibres cs hcs (x⁻¹*y))
      _ = _ := by simp
  calc
    _ ≤ ∑ _x ∈ F, log ((F.card : ℝ)*E) :=
      Finset.sum_le_sum (fun x hx => log_le_log ((visits_pos F cs).2 x hx) (hu x))
    _ = _ := by simp

def price : List (List G) → ℝ
  | [] => 0
  | d :: ds => log (width d) + price ds

theorem credit_one (F : Finset G) (d : List G) (hn : 1 ≤ d.length)
    (h : ∀ g ∈ d, (3/4:ℝ) * F.card ≤ ((overlap F g).card : ℝ)) :
    F.card * ((3/8:ℝ) * log (width d)) ≤
       total d (fun g => (overlap F g).card * log (width d)) / width d := by
  have hd : (1:ℝ) ≤ d.length := by exact_mod_cast hn
  have hp : 0 ≤ log (width d) := log_nonneg (by unfold width; linarith)
  apply (le_div_iff₀ (width_pos d)).mpr
  apply le_trans _ (total_le d (f := fun _ => (3/4:ℝ) * F.card * log (width d))
      (fun a ha => mul_le_mul_of_nonneg_right (h a ha) hp))
  rw [total_const]
  have z : width d ≤ 2*(d.length : ℝ) := by unfold width; linarith
  apply le_trans (mul_le_mul_of_nonneg_left z (by positivity))
  exact le_of_eq (by ring)

theorem credit_lb (F : Finset G) (ds : List (List G))
    (hn : ∀ d ∈ ds, 1 ≤ d.length)
    (h : ∀ d ∈ ds, ∀ g ∈ d, (3/4:ℝ) * F.card ≤ ((overlap F g).card : ℝ)) :
    F.card * ((3/8:ℝ) * price ds) ≤ credit F ds := by
  induction ds with
  | nil => simp [price, credit]
  | cons d ds ih =>
    rw [price, credit, mul_add, mul_add]
    exact add_le_add (credit_one F d (hn d (by simp)) (h d (by simp)))
        (ih (fun a ha => hn a (by simp [ha])) (fun a ha => h a (by simp [ha])))

/-- The signed ordered choice inequality in a possibly noncommutative group. -/
theorem signed_choice_bound (F : Finset G) (hF : F.Nonempty) (ds : List (List G))
    (hn : ∀ d ∈ ds, 1 ≤ d.length)
    (h : ∀ d ∈ ds, ∀ g ∈ d, (3/4:ℝ) * F.card ≤ ((overlap F g).card : ℝ))
    {E : ℝ} (hE : 0 < E)
    (fibres : ∀ cs : List (List G), signed ds cs → ∀ y, paths cs y ≤ E) :
    (3/8:ℝ) * price ds ≤ log (F.card : ℝ) + log E := by
  have hc : 0 < (F.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hF
  exact le_of_mul_le_mul_left ((credit_lb F ds hn h).trans
      (ordered_products F hF ds hE fibres)) hc

/-- The number of points lost by right translation. -/
def loss (F : Finset G) (g : G) : ℝ :=
  ∑ x ∈ F, if x*g ∈ F then (0 : ℝ) else 1

theorem overlap_loss (F : Finset G) (g : G) :
    ((overlap F g).card : ℝ) + loss F g = F.card := by
  have hc : ((overlap F g).card : ℝ) =
      ∑ x ∈ F, if x*g ∈ F then (1:ℝ) else 0 := by
    rw [← Finset.sum_filter]
    simp [overlap]
  rw [hc, loss, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _x ∈ F, (1:ℝ) := by
      apply Finset.sum_congr rfl
      intro x _
      split <;> norm_num
    _ = _ := by simp

theorem loss_mul (F : Finset G) (g h : G) :
    loss F (g*h) ≤ loss F g + loss F h := by
  let f := fun y : G => if y*h ∈ F then (0:ℝ) else 1
  have hsub : overlap F g⁻¹ ⊆ F := fun _ hx => (mem_overlap.mp hx).1
  have hle : (∑ x ∈ overlap F g, f (x*g)) ≤ loss F h := by
    rw [← reverse_overlap]
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro x _ _
    dsimp [f]
    split <;> norm_num
  apply le_trans _ (add_le_add_right hle (loss F g))
  unfold overlap
  rw [Finset.sum_filter]
  unfold loss
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  dsimp [f]
  rw [← mul_assoc]
  split_ifs <;> norm_num

theorem loss_word (F : Finset G) (w : List G) {c : ℝ}
    (h : ∀ a ∈ w, loss F a ≤ c) :
    loss F w.prod ≤ w.length * c := by
  induction w with
  | nil =>
    simp [loss]
    exact le_of_eq (Finset.sum_eq_zero fun x hx => by simp [hx])
  | cons g w ih =>
    rw [List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    exact (loss_mul F g w.prod).trans
      (add_le_add (h g (by simp)) (ih fun a ha => h a (by simp [ha])))

/-- The l-fold Cartesian power of a finite set. -/
def box (F : Finset G) (l : ℕ) : Finset (Fin l → G) :=
  Fintype.piFinset (fun _ : Fin l => F)

omit [Group G] [DecidableEq G] in
theorem card_box (F : Finset G) (l : ℕ) :
    (box F l).card = F.card ^ l := by
  simp [box, Fintype.card_piFinset]

theorem overlap_box (F : Finset G) {l : ℕ} (a : Fin l → G) :
    overlap (box F l) a = Fintype.piFinset (fun i : Fin l => overlap F (a i)) := by
  ext x
  simp only [mem_overlap, box, Fintype.mem_piFinset, Pi.mul_apply, forall_and]

theorem lift_loss (F : Finset G) {l : ℕ} (a : Fin l → G)
    (i : Fin l) (ha : ∀ j, j ≠ i → a j = 1) {R : ℝ} (_hR : 0 < R)
    (hs : loss F (a i) ≤ (F.card : ℝ) / R) :
    loss (box F l) a ≤ ((box F l).card : ℝ) / R := by
  let r : ℕ := ∏ _j ∈ (Finset.univ : Finset (Fin l)).erase i, F.card
  have hc : (box F l).card = F.card * r := by
    unfold box
    rw [Fintype.card_piFinset, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have he : (overlap (box F l) a).card = (overlap F (a i)).card * r := by
    rw [overlap_box, Fintype.card_piFinset, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    congr 1
    unfold r
    apply Finset.prod_congr rfl
    intro j hj
    rw [ha j (Finset.mem_erase.mp hj).1]
    simp [overlap]
  have ez := overlap_loss (box F l) a
  rw [hc,he,Nat.cast_mul,Nat.cast_mul] at ez
  have o := overlap_loss F (a i)
  rw [hc, Nat.cast_mul]
  have wl := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α:=ℝ) r)
  rw [div_mul_eq_mul_div] at wl
  linarith [congrArg (fun u : ℝ => u * r) o]

def short {l : ℕ} (S : Finset G) (R : ℝ) (g : Fin l → G) : Prop :=
  ∃ w : List (Fin l → G), w.prod = g ∧ (w.length : ℝ) ≤ R / 4 ∧
    ∀ a ∈ w, ∃ i : Fin l, a i ∈ S ∧ ∀ j, j ≠ i → a j = 1

/-- An arbitrary finite set with small one-sided boundary. The support
    need not generate the group for this finite inequality. -/
theorem folner_digits (F S : Finset G) (hF : F.Nonempty) {R : ℝ} (hR : 0 < R)
    (boundary : ∀ s ∈ S, loss F s ≤ (F.card : ℝ) / R)
    {l : ℕ} (ds : List (List (Fin l → G)))
    (hn : ∀ d ∈ ds, 1 ≤ d.length)
    (hs : ∀ d ∈ ds, ∀ g ∈ d, short S R g)
    {E : ℝ} (hE : 0 < E)
    (fibres : ∀ cs : List (List (Fin l → G)), signed ds cs → ∀ y, paths cs y ≤ E) :
    (3/8:ℝ) * price ds ≤ (l:ℝ) * log (F.card : ℝ) + log E := by
  have hb : (box F l).Nonempty := Fintype.piFinset_nonempty.mpr (fun _ => hF)
  have ho : ∀ d ∈ ds, ∀ g ∈ d,
      (3/4:ℝ) * (box F l).card ≤ ((overlap (box F l) g).card : ℝ) := by
    intro d hd g hg
    obtain ⟨w, hw, hw', h⟩ := hs d hd g hg
    have hh : ∀ a ∈ w, loss (box F l) a ≤ ((box F l).card : ℝ) / R := by
      intro a ha
      obtain ⟨i, hi, hj⟩ := h a ha
      exact lift_loss F a i hj hR (boundary _ hi)
    have er := (loss_word (box F l) w hh).trans
      (mul_le_mul_of_nonneg_right hw' (by positivity))
    rw [hw] at er
    have e : R / 4 * (((box F l).card : ℝ) / R) = (box F l).card / (4:ℝ) := by
      field_simp
    rw [e] at er
    linarith [overlap_loss (box F l) g]
  have z := signed_choice_bound _ hb ds hn ho hE fibres
  rw [card_box, Nat.cast_pow, log_pow] at z
  exact z

/-- Enumerate every ordered product, repeating equal endpoints. In the first
    summand at each stage the digit is zero. -/
def products : List (List G) → List G
  | [] => [1]
  | d :: ds => products ds ++ d.flatMap (fun g => (products ds).map (g * ·))

theorem count_left (xs : List G) (y g : G) :
    (xs.map (g * ·)).count y = xs.count (g⁻¹*y) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.count_cons, ih, beq_iff_eq,
      ← eq_inv_mul_iff_mul_eq]

theorem count_extras (d xs : List G) (y : G) :
    ((d.flatMap (fun g => xs.map (g * ·))).count y : ℝ) =
      total d (fun g => (xs.count (g⁻¹*y) : ℝ)) := by
  induction d with
  | nil => simp [total]
  | cons x d ih =>
    simp only [List.flatMap_cons, List.count_append, Nat.cast_add, count_left, ih, total]

theorem count_products (w : List (List G)) (y : G) :
    ((products w).count y : ℝ) = paths w y := by
  induction w generalizing y with
  | nil =>
    by_cases h : y = 1
    · simp [products, paths, h]
    · simp [products, paths, h, Ne.symm h]
  | cons d w ih =>
    simp only [products, List.count_append, Nat.cast_add, count_extras, ih, paths]

/-- End-to-end finite statement with literal list multiplicities. -/
theorem ordered_folner (F S : Finset G) (hF : F.Nonempty) {R : ℝ} (hR : 0 < R)
    (boundary : ∀ s ∈ S, loss F s ≤ (F.card : ℝ) / R)
    {l : ℕ} (ds : List (List (Fin l → G)))
    (hn : ∀ d ∈ ds, 1 ≤ d.length)
    (hs : ∀ d ∈ ds, ∀ g ∈ d, short S R g)
    {E : ℝ} (hE : 0 < E)
    (fibres : ∀ cs : List (List (Fin l → G)), signed ds cs →
      ∀ y, ((products cs).count y : ℝ) ≤ E) :
    (3/8:ℝ) * price ds ≤ (l:ℝ) * log (F.card : ℝ) + log E :=
  folner_digits F S hF hR boundary ds hn hs hE fun cs hc y => by
    rw [← count_products]
    exact fibres cs hc y

/-- The expanded version uses list quantification for sign choices, a sum of
    logs of the literal alphabet sizes and single-coordinate generator words. -/
theorem full_statement (F S : Finset G) (hF : F.Nonempty) {R : ℝ} (hR : 0 < R)
    (boundary : ∀ s ∈ S, (∑ x ∈ F, if x*s ∈ F then (0 : ℝ) else 1) ≤ (F.card : ℝ) / R)
    {l : ℕ} (ds : List (List (Fin l → G)))
    (hn : ∀ d ∈ ds, 1 ≤ d.length)
    (hs : ∀ d ∈ ds, ∀ g ∈ d, ∃ w : List (Fin l → G), w.prod = g ∧
       (w.length : ℝ) ≤ R / 4 ∧ ∀ a ∈ w, ∃ i : Fin l, a i ∈ S ∧ ∀ j, j ≠ i → a j = 1)
    {E : ℝ} (hE : 0 < E)
    (fibres : ∀ cs : List (List (Fin l → G)),
      List.Forall₂ (fun d c => c = d ∨ c = d.map Inv.inv) ds cs →
      ∀ y, ((products cs).count y : ℝ) ≤ E) :
    (3/8:ℝ) * (ds.map (fun d => log ((d.length:ℝ) + 1))).sum ≤
      (l:ℝ) * log (F.card : ℝ) + log E := by
  have hp : (ds.map (fun d => log ((d.length:ℝ) + 1))).sum = price ds := by
    clear hn hs fibres
    induction ds with
    | nil => simp [price]
    | cons d w ih =>
      rw [List.map_cons, List.sum_cons, ih, price]
      rfl
  rw [hp]
  apply ordered_folner F S hF hR boundary ds hn hs hE
  intro cs hcs
  apply fibres cs
  clear hn hs fibres hp
  induction ds generalizing cs with
  | nil =>
    cases cs with
    | nil => exact List.Forall₂.nil
    | cons => exact False.elim hcs
  | cons d w ih =>
    cases cs with
    | nil => exact False.elim hcs
    | cons c v => exact List.Forall₂.cons hcs.1 (ih v hcs.2)

end
end OrderedProducts
