import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

noncomputable section
open Finset
namespace PublicGoods

variable {I : Type} [Fintype I]

/- Normal goods. x i Q is desired private consumption at target Q. -/
def total (b : ℝ) (g : I → ℝ) := b + ∑ i, g i

def BBV (x : I → ℝ → ℝ) (w : I → ℝ) (b : ℝ) (g : I → ℝ) : Prop :=
  ∀ i, g i = max 0 (w i - x i (total b g))

theorem bbv_feasible {x : I → ℝ → ℝ} {w g : I → ℝ} {b : ℝ}
    (hx : ∀ i, Monotone (x i)) (hz : ∀ i, x i 0 = 0)
    (hw : ∀ i, 0 ≤ w i) (hb : 0 ≤ b) (h : BBV x w b g) (i : I) :
    0 ≤ g i ∧ g i ≤ w i := by
  have hg (j : I) : 0 ≤ g j := (h j).symm ▸ le_max_left _ _
  have ht : 0 ≤ total b g := add_nonneg hb (sum_nonneg fun j _ => hg j)
  refine ⟨hg i, ?_⟩
  conv_lhs => rw [h i]
  exact max_le (hw i) (sub_le_self _ (by simpa [hz i] using hx i ht))

theorem bbv_exists {x : I → ℝ → ℝ} {w : I → ℝ} {b : ℝ}
    (hx : ∀ i, Monotone (x i)) (hc : ∀ i, Continuous (x i)) :
    ∃ g, BBV x w b g := by
  let f (t : ℝ) := b + ∑ i, max 0 (w i - x i t)
  have cf : Continuous f := continuous_const.add (continuous_finsetSum _ fun i _ =>
    continuous_const.max (continuous_const.sub (hc i)))
  have lo : b ≤ f b := le_add_of_nonneg_right (sum_nonneg fun i _ => le_max_left _ _)
  have hi : f (f b) ≤ f b := add_le_add_right
    (sum_le_sum fun i _ => max_le_max le_rfl (sub_le_sub_left (hx i lo) _)) _
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc lo
    (continuous_id.sub cf).continuousOn (show (0 : ℝ) ∈ Set.Icc (b - f b) (f b - f (f b))
      from ⟨sub_nonpos.mpr lo, sub_nonneg.mpr hi⟩)
  change t - f t = 0 at ht
  refine ⟨fun i => max 0 (w i - x i t), fun i => ?_⟩
  change max 0 (w i - x i t) = max 0 (w i - x i (f t))
  rw [← sub_eq_zero.mp ht]

theorem bbv_unique {x : I → ℝ → ℝ} {w g f : I → ℝ} {b : ℝ}
    (hx : ∀ i, Monotone (x i)) (hg : BBV x w b g) (hf : BBV x w b f) : g = f := by
  have cmp {u v : I → ℝ} (hu : BBV x w b u) (hv : BBV x w b v)
      (h : total b u ≤ total b v) : total b v ≤ total b u := by
    refine add_le_add_right (sum_le_sum fun i _ => ?_) _
    rw [hv i, hu i]
    exact max_le_max le_rfl (sub_le_sub_left (hx i h) _)
  have e : total b g = total b f := (le_total _ _).elim
    (fun h => le_antisymm h (cmp hg hf h)) (fun h => le_antisymm (cmp hf hg h) h)
  funext i
  rw [hg i, hf i, e]

theorem neutrality {x : I → ℝ → ℝ} {w g : I → ℝ} {b : ℝ}
    (h : BBV x w b g) (t : I → ℝ) (active : ∀ i, t i ≠ 0 → 0 < g i)
    (cap : ∀ i, t i ≤ g i) :
    BBV x (fun i => w i - t i) (b + ∑ i, t i) (fun i => g i - t i) ∧
    total (b + ∑ i, t i) (fun i => g i - t i) = total b g ∧
    (∀ i, w i - t i - (g i - t i) = w i - g i) := by
  have e : total (b + ∑ i, t i) (fun i => g i - t i) = total b g := by
    unfold total
    rw [sum_sub_distrib]
    ring
  refine ⟨fun i => ?_, e, fun i => by ring⟩
  rw [e]
  by_cases z : t i = 0
  · simpa [z] using h i
  have a := active i z
  have eq := h i
  rcases le_total 0 (w i - x i (total b g)) with p | p
  · rw [max_eq_right p] at eq
    rw [max_eq_right (by linarith [cap i] : 0 ≤ w i - t i - x i (total b g))]
    linarith
  · rw [max_eq_left p] at eq
    linarith

theorem cobb_best {w r g : ℝ} (hr : 0 ≤ r) (hg : 0 ≤ g) (hw : g ≤ w) :
    (∀ y : ℝ, 0 ≤ y → y ≤ w → (w-y)*(r+y) ≤ (w-g)*(r+g)) ↔
      g = max 0 (w - (r+g)) := by
  constructor
  · intro h
    rcases le_total w (r+g) with a | a
    · rw [max_eq_left (by linarith)]
      have k := h 0 le_rfl (by linarith)
      by_contra ne
      have pos : 0 < g := lt_of_le_of_ne hg (Ne.symm ne)
      have k' := h (g/2) (by linarith) (by linarith)
      nlinarith [mul_nonneg (sub_nonneg.mpr a) hg]
    · rw [max_eq_right (by linarith)]
      have k := h ((w-r)/2) (by linarith) (by linarith)
      nlinarith [sq_nonneg (w-r-2*g)]
  · intro h y hy _
    rcases le_total w (r+g) with a | a
    · rw [max_eq_left (by linarith)] at h
      subst g
      nlinarith [mul_nonneg (show 0 ≤ r-w by linarith) hy]
    · rw [max_eq_right (by linarith)] at h
      nlinarith [congrArg (fun z : ℝ => z * (y-g)) h, sq_nonneg (y-g)]

/- Binary alternatives. The first coordinate is build, the second refund. -/
def value (v c : ℝ) (a : Bool) := if a then v else c
def choose (V C : ℝ) : Bool := decide (C ≤ V)
def tax (R S : ℝ) (a : Bool) := max R S - value R S a
def payoff (v c R S : ℝ) (a : Bool) := value v c a - tax R S a

theorem discrete_samuelson (V C : ℝ) (a : Bool) :
    (∀ b, value V C b ≤ value V C a) ↔
    (if a then C ≤ V else V ≤ C) := by
  cases a <;> simp [Bool.forall_bool, value]

theorem efficient (V C : ℝ) (a : Bool) :
    value V C a ≤ value V C (choose V C) := by
  apply (discrete_samuelson _ _ _).mpr
  by_cases h : C ≤ V
  · simp [choose, h]
  · simp [choose, h, le_of_not_ge h]

theorem aggregate (v : I → ℝ) (c : ℝ) (a : Bool) :
    ∑ i, value (v i) c a = value (∑ i, v i) (Fintype.card I * c) a := by
  cases a <;> simp [value]

theorem pivot_identity (v c R S : ℝ) (a : Bool) :
    payoff v c R S a = value (v+R) (c+S) a - max R S := by
  cases a <;> simp [payoff, tax, value] <;> ring

theorem dsic (v c R S report : ℝ) :
    payoff v c R S (choose (report+R) (c+S)) ≤
    payoff v c R S (choose (v+R) (c+S)) := by
  rw [pivot_identity, pivot_identity]
  linarith [efficient (v+R) (c+S) (choose (report+R) (c+S))]

theorem pivot_ir {v c : ℝ} (hv : 0 ≤ v) (hc : 0 ≤ c) (R S : ℝ) :
    0 ≤ payoff v c R S (choose (v+R) (c+S)) := by
  rw [pivot_identity, sub_nonneg]
  apply max_le
  · exact (le_add_of_nonneg_left hv).trans (efficient _ _ true)
  · exact (le_add_of_nonneg_left hc).trans (efficient _ _ false)

theorem refund_floor_fails :
    payoff 0 1 3 1 (choose (0+3) (1+1)) < 1 := by
  norm_num [payoff, tax, value, choose]

theorem no_deficit (R S : ℝ) (a : Bool) : 0 ≤ tax R S a := by
  cases a <;> simp [tax, value]

def burn (v : I → ℝ) (c : ℝ) :=
  ∑ i, tax ((∑ j, v j) - v i) (Fintype.card I * c - c)
    (choose (∑ j, v j) (Fintype.card I * c))

theorem surplus_nonneg (v : I → ℝ) (c : ℝ) : 0 ≤ burn v c :=
  sum_nonneg fun _ _ => no_deficit _ _ _

/- Continuous service q costs q². A deviation buys a new service level. -/
def welfare (V q : ℝ) := 2 * V * q - q^2

theorem continuous_samuelson {V q : ℝ} (hv : 0 ≤ V) :
    (∀ y : ℝ, 0 ≤ y → welfare V y ≤ welfare V q) ↔ 2*V = 2*q := by
  unfold welfare
  constructor
  · intro h
    nlinarith [h V hv, sq_nonneg (V-q)]
  · intro h y _
    rw [h]
    nlinarith [sq_nonneg (q-y)]

def Nash (v g : I → ℝ) (q : ℝ) : Prop :=
  0 ≤ q ∧ (∀ i, 0 ≤ g i) ∧ ∑ i, g i = q^2 ∧
  ∀ i (y : ℝ), 0 ≤ y → q^2 - g i ≤ y^2 →
    2 * v i * y - (y^2 - (q^2 - g i)) ≤ 2 * v i * q - g i

theorem nash_iff (v g : I → ℝ) (q : ℝ) :
    Nash v g q ↔ 0 ≤ q ∧ (∀ i, 0 ≤ g i) ∧ ∑ i, g i = q^2 ∧
      ∀ i, v i ≤ q ∧ (0 < g i → v i = q) := by
  constructor
  · rintro ⟨hq,hg,hs,h⟩
    refine ⟨hq,hg,hs,fun i => ?_⟩
    have le : v i ≤ q := by
      by_contra! bad
      have t := h i (v i) (by linarith) (by nlinarith [hg i])
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr bad.ne)]
    refine ⟨le,fun pos => ?_⟩
    by_contra ne
    have hp : 0 ≤ q^2 - g i := by
      rw [← hs, sub_nonneg]
      exact single_le_sum (fun j _ => hg j) (mem_univ _)
    let y := max (v i) (Real.sqrt (q^2 - g i))
    have hy : 0 ≤ y := le_trans (Real.sqrt_nonneg _) (le_max_right _ _)
    have sy := Real.sq_sqrt hp
    have yl : y < q := max_lt (lt_of_le_of_ne le ne) (by nlinarith)
    have fy : q^2 - g i ≤ y^2 := by
      have e : Real.sqrt (q^2 - g i) ≤ y := le_max_right _ _
      nlinarith [Real.sqrt_nonneg (q^2 - g i)]
    have vy : v i ≤ y := le_max_left _ _
    nlinarith [h i y hy fy, mul_pos (sub_pos.mpr yl)
      (show 0 < q+y-2*v i by linarith)]
  · rintro ⟨hq,hg,hs,h⟩
    refine ⟨hq,hg,hs,fun i y hy fy => ?_⟩
    rcases (hg i).eq_or_lt with z | p
    · have yq : q ≤ y := by nlinarith
      nlinarith [mul_nonneg (sub_nonneg.mpr yq) (sub_nonneg.mpr (h i).1)]
    · rw [(h i).2 p]
      nlinarith [sq_nonneg (q-y)]

theorem nash_peak {v g : I → ℝ} {q : ℝ} (h : Nash v g q) (hq : 0 < q) :
    ∃ i, v i = q ∧ ∀ j, v j ≤ q := by
  obtain ⟨_,_,hs,hv⟩ := (nash_iff _ _ _).mp h
  have ex : ∃ i, 0 < g i := by
    by_contra! hn
    have z : ∑ i, g i ≤ 0 := sum_nonpos fun i _ => hn i
    nlinarith
  obtain ⟨i,p⟩ := ex
  exact ⟨i,(hv i).2 p,fun j => (hv j).1⟩

theorem nash_attain [DecidableEq I] {v : I → ℝ} (i : I) (hi : 0 ≤ v i)
    (hm : ∀ j, v j ≤ v i) : Nash v (fun j => if j = i then (v i)^2 else 0) (v i) := by
  rw [nash_iff]
  refine ⟨hi,fun j => by split <;> positivity, by simp, fun j => ⟨hm j, ?_⟩⟩
  by_cases e : j = i <;> simp [e]

theorem strict_underprovision {v g : I → ℝ} {q : ℝ} (h : Nash v g q)
    (hq : 0 < q) (hv : ∀ i, 0 ≤ v i) (hp : ∀ i, ∃ j, j ≠ i ∧ 0 < v j) :
    q < ∑ i, v i := by
  classical
  obtain ⟨i,hi,_⟩ := nash_peak h hq
  obtain ⟨j,ne,p⟩ := hp i
  have e : ∑ k, (if k = i then v i else 0) < ∑ k, v k := by
    apply sum_lt_sum
    · intro k _
      split
      · next t => rw [t]
      · exact hv k
    · exact ⟨j,mem_univ _,by simpa [ne]⟩
  simpa [hi] using e

/- Centered dispersion and the pivotal frontier. -/
abbrev pop (J : Type) [Fintype J] : ℝ := Fintype.card J

structure Band (z : I → ℝ) (d : ℝ) : Prop where
  centered : ∑ i, z i = 0
  span : ∀ i j, z i - z j ≤ d
  exactSpan : ∃ i j, z i - z j = d

theorem band_limits {z : I → ℝ} {d : ℝ} (h : Band z d) (i : I) :
    -d ≤ z i ∧ z i ≤ d := by
  have hn : 0 < pop I := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)
  have a := sum_le_card_nsmul univ (fun j => z i - z j) d (fun j _ => h.span i j)
  have b := sum_le_card_nsmul univ (fun j => z j - z i) d (fun j _ => h.span j i)
  simp only [sum_sub_distrib, sum_const, h.centered, card_univ, nsmul_eq_mul] at a b
  unfold pop at hn
  constructor <;> nlinarith

def project (c : ℝ) (z : I → ℝ) (i : I) := if c ≤ 1 then 1 + z i else 1 - z i

theorem project_valid {z : I → ℝ} {d : ℝ} (h : Band z d) (hd : d ≤ 1) (c : ℝ) :
    (∀ i, 0 ≤ project c z i) ∧ ∑ i, project c z i = pop I ∧
    Band (fun i => project c z i - 1) d := by
  obtain ⟨a,b,e⟩ := h.exactSpan
  by_cases t : c ≤ 1
  · simp only [project, if_pos t, add_sub_cancel_left]
    exact ⟨fun i => by linarith [(band_limits h i).1],
      by simp [sum_add_distrib,h.centered,pop],h⟩
  · simp only [project, if_neg t]
    refine ⟨fun i => by linarith [(band_limits h i).2],
      by simp [sum_sub_distrib,h.centered,pop],?_,?_,b,a,by linarith⟩
    · simp [h.centered]
    · intro i j
      linarith [h.span j i]

def margin (n c : ℝ) := (n-1)*|1-c|
def excess (z : I → ℝ) (r : ℝ) := ∑ i, max (z i - r) 0

theorem burn_formula {z : I → ℝ} (hz : ∑ i, z i = 0) (hn : 0 < pop I) (c : ℝ) :
    burn (project c z) c = excess z (margin (pop I) c) := by
  have hs : ∑ i, project c z i = pop I := by
    by_cases t : c ≤ 1 <;> simp [project,t,sum_add_distrib,sum_sub_distrib,hz,pop]
  unfold burn excess
  rw [hs]
  apply sum_congr rfl
  intro i _
  by_cases t : c ≤ 1
  · have p : pop I * c ≤ pop I := by nlinarith
    change tax _ (pop I*c-c) (choose (pop I) (pop I*c)) = _
    simp only [tax, value, choose, decide_eq_true p, if_true, project, if_pos t, margin,
      abs_of_nonneg (sub_nonneg.mpr t), ← max_sub_sub_right, sub_self]
    rw [max_comm]
    congr 1
    ring
  · have p : ¬pop I * c ≤ pop I := by nlinarith [lt_of_not_ge t]
    change tax _ (pop I*c-c) (choose (pop I) (pop I*c)) = _
    simp only [tax, value, choose, decide_eq_false p, Bool.false_eq_true, if_false,
      project, if_neg t, margin, abs_of_neg (by linarith : 1-c < 0),
      ← max_sub_sub_right, sub_self]
    congr 1
    ring

def height (n d : ℝ) (k : ℕ) := (n-k)*d/n
def score (n d r : ℝ) (k : ℕ) := k * max (height n d k - r) 0

theorem block_bound {z : I → ℝ} {d : ℝ} (h : Band z d) (hn : 0 < pop I)
    (s : Finset I) : ∑ i ∈ s, z i ≤ s.card * height (pop I) d s.card := by
  classical
  have e := sum_add_sum_compl s z
  rw [h.centered] at e
  have a (i : I) : (pop I - s.card)*z i - ∑ j ∈ sᶜ, z j ≤ (pop I - s.card)*d := by
    have t := sum_le_card_nsmul sᶜ (fun j => z i - z j) d (fun j _ => h.span i j)
    simpa only [sum_sub_distrib, sum_const, nsmul_eq_mul,card_compl,
      Nat.cast_sub (card_le_univ s),pop] using t
  have b := sum_le_card_nsmul s (fun i => (pop I - s.card)*z i - ∑ j ∈ sᶜ, z j)
    ((pop I - s.card)*d) (fun i _ => a i)
  simp only [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at b
  unfold height
  rw [← mul_div_assoc, le_div_iff₀ hn]
  linarith [congrArg (fun x : ℝ => (s.card : ℝ)*x) e]

theorem excess_upper {z : I → ℝ} {d r L : ℝ} (h : Band z d) (hn : 0 < pop I)
    (hr : 0 ≤ r) (hl : 0 ≤ L)
    (hL : ∀ k : ℕ, 0 < k → k < Fintype.card I → score (pop I) d r k ≤ L) :
    excess z r ≤ L := by
  classical
  let s := univ.filter (fun i => r < z i)
  have eq : excess z r = ∑ i ∈ s, (z i - r) := by
    unfold excess s
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    split
    · next t => exact max_eq_left (by linarith)
    · next t => exact max_eq_right (by linarith)
  rw [eq]
  rcases s.eq_empty_or_nonempty with e | ne
  · simpa [e]
  have out : ∃ j, z j ≤ r := by
    by_contra! ht
    have hp : 0 < ∑ i, z i := sum_pos (fun i _ => hr.trans_lt (ht i))
      (univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (Nat.cast_pos.mp hn)))
    linarith [h.centered]
  obtain ⟨j,hj⟩ := out
  have lt := card_lt_univ_of_notMem (show j ∉ s by simp [s,not_lt.mpr hj])
  apply le_trans _ (hL _ (card_pos.mpr ne) lt)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  unfold score
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _))
  linarith [block_bound h hn s]

variable [DecidableEq I]

def splitZ (s : Finset I) (d : ℝ) (i : I) :=
  if i ∈ s then height (pop I) d s.card else height (pop I) d s.card - d

theorem split_band (s : Finset I) (hs : 0 < s.card) (lt : s.card < Fintype.card I)
    {d : ℝ} (hd : 0 ≤ d) : Band (splitZ s d) d := by
  have hn : 0 < pop I := Nat.cast_pos.mpr (hs.trans lt)
  obtain ⟨i,hi⟩ := card_pos.mp hs
  obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card (show s.card < #(@univ I _) by simpa)
  constructor
  · rw [← sum_add_sum_compl s]
    unfold splitZ
    rw [sum_ite_of_true (fun _ h => h), sum_ite_of_false (fun _ h => mem_compl.mp h)]
    simp only [sum_const,nsmul_eq_mul,card_compl,Nat.cast_sub lt.le,height]
    change (s.card : ℝ) * ((pop I - s.card)*d/pop I) +
      (pop I - s.card)*((pop I - s.card)*d/pop I-d) = 0
    field_simp
    ring
  · intro a b
    unfold splitZ
    split <;> split <;> linarith
  · exact ⟨i,j,by simp [splitZ,hi,hj]⟩

theorem split_excess (s : Finset I) (hn : 0 < pop I) {d r : ℝ} (hd : 0 ≤ d)
    (hr : 0 ≤ r) : excess (splitZ s d) r = score (pop I) d r s.card := by
  have le : height (pop I) d s.card ≤ d := by
    rw [height, div_le_iff₀ hn]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) s.card) hd]
  unfold excess
  rw [← sum_add_sum_compl s]
  have e : ∑ i ∈ sᶜ, max (splitZ s d i - r) 0 = 0 :=
    sum_eq_zero fun i hi => by
      rw [splitZ, if_neg (mem_compl.mp hi), max_eq_right (by linarith)]
  rw [e, add_zero]
  unfold score
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun i hi => by rw [splitZ,if_pos hi]

def burnRatio (v : I → ℝ) (c : ℝ) := burn v c / (pop I * max 1 c)

theorem burn_frontier (hn : 1 < Fintype.card I) {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 1)
    (c : ℝ) : ∃ k : ℕ, 0 < k ∧ k < Fintype.card I ∧
    (∀ j : ℕ, 0 < j → j < Fintype.card I →
      score (pop I) d (margin (pop I) c) j ≤ score (pop I) d (margin (pop I) c) k) ∧
    (∀ z : I → ℝ, Band z d → burnRatio (project c z) c ≤
      score (pop I) d (margin (pop I) c) k / (pop I * max 1 c)) ∧
    ∃ z : I → ℝ, Band z d ∧ (∀ i, 0 ≤ project c z i) ∧
      burnRatio (project c z) c = score (pop I) d (margin (pop I) c) k / (pop I * max 1 c) := by
  have n1 : 1 < pop I := by exact_mod_cast hn
  have n0 : 0 < pop I := by linarith
  have hr : 0 ≤ margin (pop I) c := mul_nonneg (by linarith) (abs_nonneg _)
  have ne : (Ioo 0 (Fintype.card I)).Nonempty := ⟨1,mem_Ioo.mpr ⟨by decide,hn⟩⟩
  obtain ⟨k,hk,m⟩ := exists_max_image _ (score (pop I) d (margin (pop I) c)) ne
  obtain ⟨a,b⟩ := mem_Ioo.mp hk
  have mx := fun j p q => m j (mem_Ioo.mpr ⟨p,q⟩)
  refine ⟨k,a,b,mx,fun z h => ?_,?_⟩
  · unfold burnRatio
    rw [burn_formula h.centered n0]
    exact div_le_div_of_nonneg_right (excess_upper h n0 hr
      (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)) mx)
      (mul_nonneg n0.le (le_trans zero_le_one (le_max_left _ _)))
  · obtain ⟨s,_,e⟩ := exists_subset_card_eq (show k ≤ #(@univ I _) by simpa using b.le)
    subst k
    have h := split_band s a b hd
    refine ⟨splitZ s d,h,(project_valid h hu c).1,?_⟩
    rw [burnRatio,burn_formula h.centered n0,split_excess s n0 hd hr]

/- Service and outlay losses. -/
def loss (n q : ℝ) := 1 - q / n
def outlayLoss (n q : ℝ) := 1 - q^2 / n^2

omit [DecidableEq I] in
theorem service_floor {v g : I → ℝ} {d q : ℝ} (hn : 0 < pop I)
    (h : Band (fun i => v i - 1) d) (he : Nash v g q) : 1 + d / pop I ≤ q := by
  obtain ⟨i,j,e⟩ := h.exactSpan
  have ge (k : I) : v k ≤ q := ((nash_iff _ _ _).mp he).2.2.2 k |>.1
  have le := single_le_sum (f := fun k => q - v k)
    (fun k _ => sub_nonneg.mpr (ge k)) (mem_univ j)
  have hz := h.centered
  simp only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at le hz
  rw [← le_sub_iff_add_le', div_le_iff₀ hn]
  unfold pop
  linarith [ge i]

omit [DecidableEq I] in
theorem riding_upper {v g : I → ℝ} {d q : ℝ} (hn : 0 < pop I) (hd : 0 ≤ d)
    (h : Band (fun i => v i - 1) d) (he : Nash v g q) :
    loss (pop I) q ≤ loss (pop I) (1 + d / pop I) ∧
    outlayLoss (pop I) q ≤ outlayLoss (pop I) (1 + d / pop I) := by
  have e := service_floor hn h he
  unfold loss outlayLoss
  exact ⟨sub_le_sub_left (div_le_div_of_nonneg_right e hn.le) _,
    sub_le_sub_left (div_le_div_of_nonneg_right (by gcongr) (sq_nonneg _)) _⟩

theorem riding_attain (hn : 1 < Fintype.card I) {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 1) :
    ∃ v g : I → ℝ, (∀ i, 0 ≤ v i) ∧ Band (fun i => v i - 1) d ∧
      Nash v g (1 + d / pop I) := by
  have n0 : 0 < pop I := Nat.cast_pos.mpr (by omega)
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  obtain ⟨b,ne⟩ := Fintype.exists_ne_of_one_lt_card hn a
  let s : Finset I := {a}
  have hs : s.card = 1 := card_singleton a
  have bh := split_band s (by omega) (by omega) hd
  let v := project 2 (splitZ s d)
  have pv := project_valid bh hu 2
  have eq : v b = 1 + d / pop I := by
    have nb : b ∉ s := by simpa [s]
    simp only [v,project,if_neg (by norm_num : ¬(2:ℝ) ≤ 1),splitZ,if_neg nb,height,hs,Nat.cast_one]
    field_simp
    ring
  have hm (j : I) : v j ≤ v b := by
    have nb : b ∉ s := by simpa [s]
    simp only [v,project,if_neg (by norm_num : ¬(2:ℝ) ≤ 1),splitZ,if_neg nb]
    split <;> linarith
  rw [← eq]
  exact ⟨v,_,pv.1,pv.2.2,nash_attain (v := v) b (pv.1 b) hm⟩


/- Joint envelope at prescribed upper and lower endpoints. -/
def residual (n p b : ℝ) (k : ℕ) := (n-k-1)*b-k*p
def joint (n p b r : ℝ) (k : ℕ) :=
  k * max (p-r) 0 + max (residual n p b k - r) 0

omit [DecidableEq I] in
theorem joint_upper {z : I → ℝ} {p b r : ℝ} (hz : ∑ i, z i = 0)
    (box : ∀ i, -b ≤ z i ∧ z i ≤ p) (hb : 0 ≤ b) (hr : 0 ≤ r) (k : ℕ) :
    excess z r ≤ joint (pop I) p b r k := by
  classical
  let s := univ.filter (fun i => r < z i)
  have eq : excess z r = ∑ i ∈ s, (z i - r) := by
    unfold excess s
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    split
    · next t => exact max_eq_left (by linarith)
    · next t => exact max_eq_right (by linarith)
  rw [eq]
  unfold joint
  rcases le_or_gt s.card k with sm | lg
  · have h := sum_le_card_nsmul s (fun i => z i - r) (max (p-r) 0)
      (fun i _ => le_trans (by linarith [(box i).2]) (le_max_left _ _))
    rw [nsmul_eq_mul] at h
    exact h.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr sm) (le_max_right _ _)).trans
      (le_add_of_nonneg_right (le_max_right _ _)))
  · have eqs := sum_add_sum_compl s z
    rw [hz] at eqs
    have low := sum_le_card_nsmul sᶜ (fun i => -z i) b (fun i _ => by linarith [(box i).1])
    simp only [sum_neg_distrib,nsmul_eq_mul,card_compl,Nat.cast_sub (card_le_univ s)] at low
    have ck : (k : ℝ) + 1 ≤ s.card := by exact_mod_cast lg
    have t := mul_le_mul_of_nonneg_left (le_max_left (p-r) 0) (Nat.cast_nonneg (α := ℝ) k)
    have u := le_max_left (residual (pop I) p b k - r) 0
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    unfold residual pop at *
    linarith [mul_le_mul_of_nonneg_right ck (add_nonneg hb hr)]

def three (s : Finset I) (a : I) (p b : ℝ) (i : I) :=
  if i ∈ s then p else if i = a then residual (pop I) p b s.card else -b

theorem three_sum (s : Finset I) (a : I) (ha : a ∉ s) (p b : ℝ) (f : ℝ → ℝ) :
    ∑ i, f (three s a p b i) = s.card * f p + f (residual (pop I) p b s.card) +
      (pop I - s.card - 1) * f (-b) := by
  rw [← sum_add_sum_compl s, ← add_sum_erase _ _ (mem_compl.mpr ha : a ∈ sᶜ)]
  have e : ∑ i ∈ s, f (three s a p b i) = ∑ _i ∈ s, f p :=
    sum_congr rfl fun i hi => by simp [three,hi]
  have u : ∑ i ∈ sᶜ.erase a, f (three s a p b i) = ∑ _i ∈ sᶜ.erase a, f (-b) := by
    apply sum_congr rfl
    intro i hi
    obtain ⟨ne,ni⟩ := mem_erase.mp hi
    simp [three,ne,mem_compl.mp ni]
  rw [e,u,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_erase_of_mem (mem_compl.mpr ha : a ∈ sᶜ),
    Nat.cast_sub (card_pos.mpr ⟨a,mem_compl.mpr ha⟩ : 1 ≤ #sᶜ),card_compl,
    Nat.cast_sub (card_le_univ s)]
  simp [three,ha,pop,add_assoc]

theorem joint_attain {k : ℕ} (hk : 0 < k) (lt : k + 1 < Fintype.card I)
    {p b r : ℝ} (hp : 0 ≤ p) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (lo : -b ≤ residual (pop I) p b k) (hi : residual (pop I) p b k ≤ p) :
    ∃ z : I → ℝ, Band z (p+b) ∧ (∀ i, -b ≤ z i ∧ z i ≤ p) ∧ (∃ i, z i = p) ∧
      excess z r = joint (pop I) p b r k := by
  obtain ⟨s,_,e⟩ := exists_subset_card_eq (show k ≤ #(@univ I _) by rw [card_univ]; omega)
  subst k
  obtain ⟨i,hi'⟩ := card_pos.mp hk
  obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card
    (show s.card < #(@univ I _) by rw [card_univ]; omega)
  obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card
    (show #(insert a s) < #(@univ I _) by rwa [card_insert_of_notMem ha,card_univ])
  simp only [mem_insert,not_or] at hj
  let z := three s a p b
  have box (l : I) : -b ≤ z l ∧ z l ≤ p := by
    unfold z three
    split
    · constructor <;> linarith
    · split <;> constructor <;> linarith
  have ep : z i = p := if_pos hi'
  have eb : z j = -b := by simp [z,three,hj.1,hj.2]
  refine ⟨z,⟨?_,fun l m => by linarith [(box l).2,(box m).1],i,j,by linarith⟩,
    box,⟨i,ep⟩,?_⟩
  · have e := three_sum s a ha p b id
    simp only [id_eq,residual] at e
    unfold z
    linarith
  · have e := three_sum s a ha p b (fun t => max (t-r) 0)
    rw [max_eq_right (by linarith : -b-r ≤ 0), mul_zero,add_zero] at e
    exact e

/- Links to the demand and marginal formulations. -/
omit [DecidableEq I] in
theorem demand_equilibrium {x f : I → ℝ → ℝ} {w g : I → ℝ} {b : ℝ}
    (mono : ∀ i, StrictMono (f i))
    (inv : ∀ i t, f i (t + x i t) = t) :
    BBV x w b g ↔ ∀ i, g i = max 0
      (f i (w i + (total b g - g i)) - (total b g - g i)) := by
  unfold BBV
  apply forall_congr'
  intro i
  let t := total b g
  let u := w i + (t - g i)
  have le : f i u ≤ t ↔ w i - x i t ≤ g i := by
    calc
      _ ↔ f i u ≤ f i (t + x i t) := by rw [inv]
      _ ↔ u ≤ t + x i t := (mono i).le_iff_le
      _ ↔ _ := by unfold u; constructor <;> intro <;> linarith
  have eq : f i u = t ↔ w i - x i t = g i := by
    calc
      _ ↔ f i u = f i (t + x i t) := by rw [inv]
      _ ↔ u = t + x i t := (mono i).injective.eq_iff
      _ ↔ _ := by unfold u; constructor <;> intro <;> linarith
  change g i = max 0 (w i - x i t) ↔ g i = max 0 (f i u - (t - g i))
  rcases lt_trichotomy (g i) 0 with h | h | h
  · constructor <;> intro e <;> linarith [le_max_left 0 (w i - x i t),
      le_max_left 0 (f i u - (t - g i))]
  · rw [h] at le ⊢
    simp only [sub_zero, eq_comm (a := (0:ℝ)), max_eq_left_iff, sub_nonpos,le]
  · have aux (y : ℝ) : g i = max 0 y ↔ y = g i := by
      rcases le_total 0 y with a | a
      · rw [max_eq_right a,eq_comm]
      · rw [max_eq_left a]
        constructor <;> intro <;> linarith
    rw [aux,aux,← eq]
    constructor <;> intro <;> linarith

def net (u : I → ℝ → ℝ) (C : ℝ → ℝ) (q : ℝ) := (∑ i, u i q) - C q

omit [DecidableEq I] in
theorem marginal_rule {u : I → ℝ → ℝ} {C : ℝ → ℝ} {q c : ℝ} {m : I → ℝ}
    (hq : 0 < q) (du : ∀ i, HasDerivAt (u i) (m i) q) (dc : HasDerivAt C c q)
    (support : ∀ y : ℝ, 0 ≤ y → net u C y ≤ net u C q + ((∑ i, m i)-c)*(y-q)) :
    (∀ y : ℝ, 0 ≤ y → net u C y ≤ net u C q) ↔ ∑ i, m i = c := by
  constructor
  · intro opt
    have h : IsLocalMax (net u C) q :=
      Filter.eventually_of_mem (Ioi_mem_nhds hq) fun y hy => opt y (le_of_lt hy)
    exact sub_eq_zero.mp (h.hasDerivAt_eq_zero
      ((HasDerivAt.fun_sum fun i _ => du i).sub dc))
  · intro h y hy
    simpa [h] using support y hy

omit [DecidableEq I] in
theorem oriented_cover {v : I → ℝ} {d : ℝ} (h : Band (fun i => v i - 1) d)
    (c : ℝ) : ∃ z : I → ℝ, Band z d ∧ project c z = v := by
  by_cases t : c ≤ 1
  · exact ⟨fun i => v i - 1,h,by funext i; simp [project,t]⟩
  obtain ⟨i,j,e⟩ := h.exactSpan
  refine ⟨fun i => -(v i - 1),⟨?_,?_,j,i,by linarith⟩,?_⟩
  · rw [sum_neg_distrib,h.centered,neg_zero]
  · intro a b
    linarith [h.span b a]
  · funext a
    simp [project,t]

theorem joint_project {k : ℕ} (hk : 0 < k) (lt : k + 1 < Fintype.card I)
    {p b c : ℝ} (hp : 0 ≤ p) (hb : 0 ≤ b) (hd : p+b ≤ 1) (hc : c ≤ 1)
    (lo : -b ≤ residual (pop I) p b k) (hi : residual (pop I) p b k ≤ p) :
    ∃ v g : I → ℝ, (∀ i, 0 ≤ v i) ∧ Band (fun i => v i - 1) (p+b) ∧
      Nash v g (1+p) ∧ burn v c = joint (pop I) p b (margin (pop I) c) k := by
  have n1 : 1 < pop I := by
    have h : 1 < Fintype.card I := by omega
    exact_mod_cast h
  have hr : 0 ≤ margin (pop I) c := mul_nonneg (by linarith) (abs_nonneg _)
  obtain ⟨z,h,box,⟨i,e⟩,he⟩ := joint_attain hk lt hp hb hr lo hi
  have pv := project_valid h hd c
  have vi : project c z i = 1 + p := by simp [project,hc,e]
  have hm (j : I) : project c z j ≤ project c z i := by
    rw [vi,project,if_pos hc]
    exact add_le_add le_rfl (box j).2
  rw [← vi]
  exact ⟨project c z,_,pv.1,pv.2.2,nash_attain i (pv.1 i) hm,
    (burn_formula h.centered (by linarith) c).trans he⟩

omit [DecidableEq I] in
theorem normalized_strict {v g : I → ℝ} {d q : ℝ} (hn : 1 < Fintype.card I)
    (hu : d ≤ 1) (h : Band (fun i => v i - 1) d) (he : Nash v g q) :
    q < ∑ i, v i := by
  have n1 : 1 < pop I := by exact_mod_cast hn
  have n0 : 0 < pop I := by linarith
  obtain ⟨a,b,e⟩ := h.exactSpan
  have hd : 0 ≤ d := by linarith [h.span a a]
  have hq : 0 < q := lt_of_lt_of_le (by positivity) (service_floor n0 h he)
  have hp (i : I) : 0 < v i := by
    classical
    have t := sum_le_card_nsmul (univ.erase i) (fun j => v j - v i) d
      (fun j _ => by linarith [h.span j i])
    have tt := sum_erase_add univ (fun j => v j - v i) (mem_univ i)
    have hz := h.centered
    rw [nsmul_eq_mul,card_erase_of_mem (mem_univ i),card_univ,
      Nat.cast_sub (by omega : 1 ≤ Fintype.card I),Nat.cast_one] at t
    rw [sub_self,add_zero] at tt
    rw [tt,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at t
    simp only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at hz
    unfold pop at *
    nlinarith
  apply strict_underprovision he hq (fun i => (hp i).le)
  intro i
  obtain ⟨j,ne⟩ := Fintype.exists_ne_of_one_lt_card hn i
  exact ⟨j,ne,hp j⟩

theorem tie_score {n : ℕ} (hn : 1 < n) {d : ℝ} (hd : 0 ≤ d)
    (j : ℕ) (hj : j < n) :
    score n d 0 j ≤ score n d 0 (n / 2) ∧
    score n d 0 (n / 2) = (n / 2 : ℕ) * ((n : ℝ) - (n / 2 : ℕ)) * d / n := by
  have pn : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have f (k : ℕ) (hk : k ≤ n) :
      score n d 0 k = k * ((n : ℝ)-k)*d/n := by
    have nz : 0 ≤ (n : ℝ) - k := sub_nonneg.mpr (Nat.cast_le.mpr hk)
    unfold score height
    rw [sub_zero,max_eq_left (by positivity)]
    ring
  rw [f j hj.le,f (n/2) (by omega)]
  refine ⟨div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hd) pn.le,rfl⟩
  rcases le_or_gt j (n/2) with e | e
  · have a : (j : ℝ) ≤ (n/2 : ℕ) := by exact_mod_cast e
    have b : (j : ℝ) + (n/2 : ℕ) ≤ n := by exact_mod_cast (show j + n/2 ≤ n by omega)
    nlinarith
  · have a : ((n/2 : ℕ) : ℝ) ≤ j := by exact_mod_cast e.le
    have b : (n : ℝ) ≤ (j : ℝ) + (n/2 : ℕ) := by exact_mod_cast (show n ≤ j + n/2 by omega)
    nlinarith

end PublicGoods
