import Residual
import WeightedCollection

/- A common bound for signed products with no limit on the number of inputs.
   Technical work by ChatGPT/Codex under Willy Nilsson's direction. -/

namespace LeadingBrackets
noncomputable section

variable {X G : Type*} [Group G] {c k T : ℕ}

structure Regime (X G : Type*) [Group G] (c k T : ℕ) where
  D : Data X G c
  positive : 1 ≤ k
  top : X → Bool
  flip : X → X
  key : X → ℕ
  inv_val : ∀ x, D.val (flip x) = (D.val x)⁻¹
  inv_grade : ∀ x, D.wt (flip x) = D.wt x
  inv_top : ∀ x, top (flip x) = top x
  central : ∀ x, D.wt x = k → top x = true → ∀ g, Commute (D.val x) g
  higher : ∀ x, k < D.wt x → top x = true → D.val x = 1
  bound : ∀ x, D.val x ≠ 1 → key x < T
  order : ∀ x y, D.wt x < D.wt y → D.val y ≠ 1 → key x < key y

namespace Regime
variable (S : Regime X G c k T)

def Good (x : X) := k ≤ S.D.wt x ∧ S.top x = false ∧ S.D.val x ≠ 1
abbrev Letter := {x : X // S.Good x}

def alphabet : WeightedCollection.Alphabet S.Letter G T where
  wt x := S.D.wt x.val
  val x := S.D.val x.val
  key x := S.key x.val
  pos x := S.D.pos x.val
  bound x := S.bound _ x.property.2.2
  cross x y := by
    let z := S.D.br (S.flip y.val) x.val
    have e : S.D.val x.val * S.D.val y.val =
        S.D.val y.val * S.D.val z * S.D.val x.val := by
      unfold z
      rw [S.D.eval_br,S.inv_val]
      unfold bracket
      group
    by_cases hz : S.D.val z = 1
    · exact Or.inl (by rw [e,hz,mul_one])
    have hg : S.D.wt z = S.D.wt x.val + S.D.wt y.val := by
      unfold z
      rw [S.D.grade, S.inv_grade, Nat.add_comm]
    have hx := x.property.1
    have hy := y.property.1
    have h := S.positive
    have hn : S.top z = false := Bool.eq_false_iff.mpr fun htop =>
      hz (S.higher z (by omega) htop)
    exact Or.inr ⟨⟨z,by exact ⟨by omega,hn,hz⟩⟩,hg.ge,S.order x.val z (by omega) hz,e⟩

def sign (negative : Bool) (g : G) : G := if negative then g⁻¹ else g

theorem wrap (rs : List X) (hw : heavy S.D k rs) (ht : ∀ x ∈ rs, S.top x = false) :
    ∃ ys : List S.Letter, ev S.D rs = WeightedCollection.ev S.alphabet ys ∧
      ys.length ≤ rs.length := by
  induction rs with
  | nil => exact ⟨[], by simp⟩
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := (heavy_cons S.D _ _ _).mp hw
    obtain ⟨ys,he,hl⟩ := ih hxs (fun z hz => ht _ (List.mem_cons_of_mem _ hz))
    by_cases h : S.D.val x = 1
    · exact ⟨ys,by simp [h,he],hl.trans (Nat.le_succ _)⟩
    let z : S.Letter := ⟨x,hx,ht x (List.mem_cons_self ..),h⟩
    exact ⟨z::ys,by rw [ev_cons,he,WeightedCollection.ev_cons]; rfl,
      Nat.succ_le_succ hl⟩

theorem wrap_signed (rs : List X) (b : Bool) (hw : heavy S.D k rs)
    (ht : ∀ x ∈ rs, S.top x = false) :
    ∃ ys : List S.Letter, sign b (ev S.D rs) = WeightedCollection.ev S.alphabet ys ∧
      ys.length ≤ rs.length := by
  cases b with
  | false => exact S.wrap rs hw ht
  | true =>
    have he (us : List X) : (ev S.D us)⁻¹ = ev S.D (us.reverse.map S.flip) := by
      induction us with
      | nil => simp
      | cons x xs ih => simp [List.reverse_cons,S.inv_val,ih]
    obtain ⟨ys,hy,hl⟩ := S.wrap (rs.reverse.map S.flip)
      (by
        intro z hz
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
        rw [S.inv_grade]
        exact hw x (List.mem_reverse.mp hx))
      (by
        intro z hz
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
        rw [S.inv_top]
        exact ht x (List.mem_reverse.mp hx))
    exact ⟨ys,(he rs).trans hy,by simpa using hl⟩

def retained (t : Tree X) := ev S.D ((choices S.D t).filter S.top)

theorem isCentral (t : Tree X) (ht : proper S.D t) (hk : k = leaves t)
    (g : G) : Commute (S.retained t) g := by
  obtain ⟨ws,_,_,hl,_⟩ := expansion S.D t ht
  unfold retained
  rw [← hl,← hk]
  exact commute_retained S.D k S.top S.central ws g

abbrev Rows (X : Type*) := List (Tree X × Bool)

def valid (l : Rows X) : Prop :=
  ∀ a ∈ l, proper S.D a.1 ∧ k = leaves a.1

def words (l : Rows X) := (l.map fun a => sign a.2 (evaluate S.D a.1)).prod

def mainPart (l : Rows X) := (l.map fun a => sign a.2 (S.retained a.1)).prod

def cost (c : ℕ) (l : Rows X) := (l.map fun a => budget c a.1).sum

theorem before_sorting (l : Rows X) (hl : S.valid l) :
    ∃ ys : List S.Letter, S.words l = S.mainPart l * WeightedCollection.ev S.alphabet ys ∧
      ys.length ≤ cost c l ∧ ∀ g, Commute (S.mainPart l) g := by
  induction l with
  | nil => exact ⟨[],by simp [words,cost,mainPart]⟩
  | cons a l ih =>
    obtain ⟨ht,hk⟩ := hl a (List.mem_cons_self ..)
    have hla : S.valid l := fun x hx => hl _ (List.mem_cons_of_mem _ hx)
    obtain ⟨ys,he,hn,hc⟩ := ih hla
    obtain ⟨rs,hr,hw,htop,hb⟩ := residual S.D k S.top S.central S.higher a.1 ht hk
    obtain ⟨zs,hz,hz'⟩ := S.wrap_signed rs a.2 hw htop
    have hc' (g : G) : Commute (sign a.2 (S.retained a.1)) g := by
      have := S.isCentral a.1 ht hk g
      unfold sign
      split
      · exact this.inv_left
      · exact this
    have hstep : sign a.2 (evaluate S.D a.1) =
        sign a.2 (S.retained a.1) * WeightedCollection.ev S.alphabet zs := by
      change evaluate S.D a.1 = S.retained a.1 * ev S.D rs at hr
      rw [hr, ← hz]
      unfold sign
      split
      · rw [mul_inv_rev]
        exact ((S.isCentral a.1 ht hk _).inv_left).symm.eq
      · rfl
    refine ⟨zs ++ ys,?_,?_,?_⟩
    · change sign a.2 (evaluate S.D a.1) * S.words l =
        sign a.2 (S.retained a.1) * S.mainPart l * _
      rw [hstep, he, WeightedCollection.ev_append, mul_assoc, mul_assoc,
        ← mul_assoc (WeightedCollection.ev S.alphabet zs), (hc _).symm.eq, mul_assoc]
    · rw [List.length_append]
      exact Nat.add_le_add (hz'.trans hb) hn
    · exact fun g => (hc' g).mul_left (hc g)

/-- Uniform for all signs and all lists of proper trees of the same top
weight. The subtype of the returned list excludes identities, lower weights
and all top-rate letters, including those created during sorting. -/
theorem full_statement (l : Rows X) (hl : S.valid l) :
    ∃ ys : List S.Letter, S.words l = S.mainPart l * WeightedCollection.ev S.alphabet ys ∧
      ys.Pairwise (fun i j => S.key i.val ≤ S.key j.val) ∧
      ∀ j : ℕ, (WeightedCollection.count S.alphabet j ys : ℝ) ≤
        ((cost c l + 1 : ℝ) * Real.exp 1 ^ T)^j := by
  obtain ⟨zs,hz,hb,_⟩ := S.before_sorting l hl
  obtain ⟨ys,he,hs,hm⟩ := WeightedCollection.full_statement S.alphabet zs
  refine ⟨ys,by rw [hz,he],hs,fun j => (hm j).trans ?_⟩
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (add_le_add (Nat.cast_le.mpr hb) le_rfl) (by positivity)) _

end Regime
end
end LeadingBrackets
