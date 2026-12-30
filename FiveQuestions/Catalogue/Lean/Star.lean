module

public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-! Section by a ray of the compact family of oscillator images,
and uniform inversion of the finite recurrence for the short arcs. -/
public noncomputable section
namespace FiveQuestions.Star
open Set

variable {X : Type*} [TopologicalSpace X] [T2Space X]

theorem closed_bundle {Y : Type*} [TopologicalSpace Y]
    {s : Set Y} {p : Y → X}
    (hc : IsCompact s) (hp : Continuous p)
    (hb : IsPreconnected (p '' s))
    (hf : ∀ x ∈ p '' s, IsPreconnected (s ∩ p ⁻¹' {x})) :
    IsPreconnected s := by
  rw [isPreconnected_closed_iff]
  intro u v hu hv h huv hvv
  have hh : p '' s ⊆ p '' (s ∩ u) ∪ p '' (s ∩ v) := by
    rintro x ⟨a, ha, rfl⟩
    rcases h ha with h1 | h1
    · exact Or.inl ⟨a, ⟨ha,h1⟩,rfl⟩
    · exact Or.inr ⟨a, ⟨ha,h1⟩,rfl⟩
  obtain ⟨a,ha,hau⟩ := huv
  obtain ⟨b,hb',hbv⟩ := hvv
  obtain ⟨x, hx, ⟨c, ⟨hc',hcu⟩, he⟩, ⟨d, ⟨hd',hdv⟩, he'⟩⟩ :=
    isPreconnected_closed_iff.mp hb _ _
      (((hc.inter_right hu).image hp).isClosed)
      (((hc.inter_right hv).image hp).isClosed)
      hh ⟨p a, ⟨a, ha, rfl⟩, a, ⟨ha,hau⟩, rfl⟩
         ⟨p b, ⟨b, hb',rfl⟩, b, ⟨hb',hbv⟩,rfl⟩
  obtain ⟨z,⟨hz,_⟩,hzu,hzv⟩ :=
    isPreconnected_closed_iff.mp (hf x hx) u v hu hv
      (fun _ hl => h hl.1) ⟨c,⟨hc',he⟩,hcu⟩ ⟨d,⟨hd',he'⟩,hdv⟩
  exact ⟨z,hz,hzu,hzv⟩

theorem ray_fill {s : Set (X × ℝ)}
    (hc : IsCompact s) (hb : IsPreconnected (Prod.fst '' s))
    (hf : ∀ x ∈ Prod.fst '' s, IsPreconnected (s ∩ Prod.fst ⁻¹' {x}))
    (h0 : (0 : ℝ) ∈ Prod.snd '' s) {a : ℝ} (ha : a ∈ Prod.snd '' s) :
    Icc (0 : ℝ) a ⊆ Prod.snd '' s := by
  have h := (closed_bundle hc continuous_fst hb hf).image _ continuous_snd.continuousOn
  intro r hr
  obtain ⟨z,hz,hl,hu⟩ :=
    isPreconnected_closed_iff.mp h (Iic r) (Ici r) isClosed_Iic isClosed_Ici
      (fun t _ => le_total t r) ⟨0,h0,hr.1⟩ ⟨a,ha,hr.2⟩
  exact (le_antisymm (show z ≤ r from hl) (show r ≤ z from hu)) ▸ hz

theorem energy_shift {ρ δ a d x b t : ℝ}
    (hr : ρ = 1 + δ^2*a)
    (he : x = ρ^2*(1-b) + 2*δ^2*(1+δ^2*t)*d) :
    x - (1-b + 2*δ^2*(d+a)) =
      δ^4*(a^2*(1-b)+2*t*d) - 2*δ^2*a*b := by
  rw [he,hr]
  ring

theorem compose_steps {u v z q r p s g h w : ℝ}
    (hu : u = q*v - p*w + g) (hv : v = r*z - s*w + h) :
    u = (q*r)*z - (p+q*s)*w + (g+q*h) := by
  rw [hu, hv]
  ring

theorem paired_bound {q r p s p₀ P Q F g h : ℝ}
    (hq : 0 ≤ q) (hr : 0 ≤ r) (hc : q*r ≤ 3/4)
    (hu : q ≤ Q) (hp : p₀ ≤ p) (hs : 0 ≤ s)
    (ha : p ≤ P) (hb : s ≤ P) (hg : |g| ≤ F) (hh : |h| ≤ F) :
    (0 ≤ q*r ∧ q*r ≤ 3/4) ∧
    (p₀ ≤ p+q*s ∧ p+q*s ≤ (1+Q)*P) ∧
    |g+q*h| ≤ (1+Q)*F := by
  refine ⟨⟨mul_nonneg hq hr, hc⟩, ⟨hp.trans (le_add_of_nonneg_right
    (mul_nonneg hq hs)), ?_⟩, ?_⟩
  · rw [add_mul, one_mul]
    exact add_le_add ha (mul_le_mul hu hb hs (hq.trans hu))
  · rw [add_mul, one_mul]
    refine (abs_add_le _ _).trans (add_le_add hg ?_)
    rw [abs_mul, abs_of_nonneg hq]
    exact mul_le_mul hu hh (abs_nonneg _) (hq.trans hu)

def chain (q f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => q i * chain q f i + f i

theorem chain_bound {q f : ℕ → ℝ} {B : ℝ}
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 3/4)
    (hf : ∀ i, |f i| ≤ B) (k : ℕ) : |chain q f k| ≤ 4*B := by
  have hb := (abs_nonneg _).trans (hf 0)
  induction k with
  | zero => rw [chain, abs_zero]; positivity
  | succ i ih =>
    rw [chain]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (hq i).1]
    have h := mul_le_mul (hq i).2 ih (abs_nonneg _) (by norm_num)
    linarith only [h,hf i]

theorem response {q p : ℕ → ℝ} {a : ℝ}
    (hq : ∀ i, 0 ≤ q i) (hp : ∀ i, a ≤ p i) (ha : 0 < a)
    (i : ℕ) : a ≤ chain q p (i+1) := by
  induction i with
  | zero => simpa [chain] using hp 0
  | succ i ih =>
    rw [chain]
    exact (hp _).trans (le_add_of_nonneg_left (mul_nonneg (hq _) (ha.le.trans ih)))

theorem solve_chain {q p f : ℕ → ℝ} {P F a : ℝ}
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 3/4)
    (hp : ∀ i, a ≤ p i ∧ p i ≤ P)
    (hf : ∀ i, |f i| ≤ F) (ha : 0 < a) (n : ℕ) :
    ∃ (w : ℝ) (u : ℕ → ℝ), u 0 = 0 ∧ u (n+1) = 0 ∧
      (∀ i, u (i+1) = q i*u i - p i*w + f i) ∧
      |w| ≤ 4*F/a ∧ (∀ i, |u i| ≤ 4*F + 4*P*(4*F/a)) := by
  have hm := response (fun i => (hq i).1) (fun i => (hp i).1) ha n
  have hm' := ha.trans_le hm
  let w := chain q f (n+1) / chain q p (n+1)
  have hw : |w| ≤ 4*F/a := by
    unfold w
    rw [abs_div, abs_of_pos hm']
    rw [div_le_div_iff₀ hm' ha]
    have hb := chain_bound hq hf (n+1)
    exact mul_le_mul hb hm ha.le ((abs_nonneg _).trans hb)
  refine ⟨w, fun k => chain q f k - chain q p k * w,
      by simp [chain], ?_, ?_, hw, ?_⟩
  · exact sub_eq_zero.mpr (mul_div_cancel₀ _ hm'.ne').symm
  · intro i
    simp only [chain]
    ring
  · intro i
    refine (abs_sub _ _).trans (add_le_add (chain_bound hq hf i) ?_)
    rw [abs_mul]
    have hv : ∀ j, |p j| ≤ P := fun j => by
      rw [abs_of_pos (ha.trans_le (hp j).1)]
      exact (hp j).2
    have hm0 := chain_bound hq hv i
    exact mul_le_mul hm0 hw (abs_nonneg _) ((abs_nonneg _).trans hm0)

theorem chain_unique {q p f u : ℕ → ℝ} {w : ℝ}
    (h0 : u 0 = 0)
    (hu : ∀ i, u (i+1) = q i*u i - p i*w + f i)
    (n : ℕ) :
    u n = chain q f n - chain q p n*w := by
  induction n with
  | zero => simp [h0, chain]
  | succ i ih =>
    rw [hu, ih, chain, chain]
    ring

#print axioms compose_steps
#print axioms paired_bound
#print axioms chain_bound
#print axioms response
#print axioms solve_chain
#print axioms chain_unique
#print axioms closed_bundle
#print axioms ray_fill
#print axioms energy_shift
end FiveQuestions.Star
