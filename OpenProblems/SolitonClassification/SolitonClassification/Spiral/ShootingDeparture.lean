import SolitonClassification.Spiral.RotatingPassage
import SolitonClassification.Ray.FadePowers
import SolitonClassification.Ray.RadialShooting

/-! # Departure at a prescribed cubic radius with optional simultaneous equations -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Spiral

section
open RadialTurns
variable {a b L t r s l h d c : ℝ} {u : PeriodicSupportProfile a b L}

variable {T A K ε m σ τ : ℝ} {x : PeriodicSupportProfile 1 b 0}

open Ray (Jet rate slow fade)
variable {q R : ℝ}

open Ray.Jet
variable {δ : ℝ} {y : ℝ → Jet} {z : Jet}

open Ray (fade_le fade_pos fade_power)
namespace Strip
variable (w0 : Strip x L R q)
include w0

theorem orientation {σ : ℝ} (o : 0 < σ*(jet x L).u) (p : 0 < ahead (jet x L) b (slow L)) :
    0 < σ*(jet x R).u := by
  by_contra! j
  have c : ContinuousOn (fun r => σ*(jet x r).u) (Icc L R) := by
    intro r hr
    have s := jet_rates x (by linarith [w0.start,hr.1] : 0 < r)
    exact (s.du.const_mul σ).continuousAt.continuousWithinAt
  obtain ⟨r,i,d⟩ := intermediate_value_Icc' w0.order c ⟨j,o.le⟩
  have v : (jet x r).u = 0 := (mul_eq_zero.mp d).resolve_left (left_ne_zero_of_mul o.ne')
  have w := (w0.restrict i).backward (left_mem_Icc.mpr i.1)
  have a : ahead (jet x r) b (slow r) ≤ 0 := by
    unfold ahead Ray.Jet.P Ray.Jet.A
    rw [v]
    linarith only [(jet x r).Z0,sq_nonneg (b*slow r)]
  exact p.not_ge (w.trans (mul_nonpos_of_nonpos_of_nonneg a (sq_nonneg _)))

theorem lifetime {p : ℝ} (u : 0 < p) (v : p ≤ ahead (jet x L) b (slow L)) :
    R ≤ 9*q^2*L^4/p := by
  have o := w0.order
  have l : 0 ≤ L := by linarith [w0.start]
  have r : 1 ≤ R := by linarith [w0.start]
  have b₁ : p ≤ 9*q^2*fade L R^2 := by
    unfold ahead at v
    linarith only [v,w0.P_at (left_mem_Icc.mpr o)]
  have d : R*fade L R^2 ≤ L^4 := by
    have g : R ≤ R^4 := by simpa using
      (pow_le_pow_right₀ r (by decide : (1:ℕ) ≤ 4))
    have w : fade L R^2 ≤ fade L R := by
      simpa [sq] using mul_le_mul_of_nonneg_left (fade_le l o) (fade_pos L R).le
    exact (mul_le_mul g w (sq_nonneg _) (by positivity)).trans (fade_power w0.start o)
  apply (le_div_iff₀ u).mpr
  linarith only [mul_le_mul_of_nonneg_left b₁ (zero_le_one.trans r),
    mul_le_mul_of_nonneg_left d (sq_nonneg q)]

end Strip

end

/-! ## The initial growth dominates the entire rotational correction -/

section
open RadialTurns
variable {a b L t r s l h d c : ℝ} {u : PeriodicSupportProfile a b L}

variable {T A K ε m σ τ : ℝ} {x : PeriodicSupportProfile 1 b 0}

open Ray (Jet rate slow fade)
variable {q R : ℝ}

open Ray.Jet
variable {δ : ℝ} {y : ℝ → Jet} {z : Jet}

theorem small_cost (p : 1000≤L) (e : |b|≤ε) :
    256*(b*slow L)^2 ≤ floor L ε/2 := by
  have l : 0<L := by linarith
  have a : 128≤L^2 := by linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1000) p 2]
  have w : |16*(b*slow L)| ≤ ε/(8*L^2) := by
    unfold slow
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<16),
      abs_of_pos (show 0<1/L^4 by positivity)]
    have h := mul_le_mul_of_nonneg_left a ((abs_nonneg _).trans e)
    field_simp
    linarith only [e,h]
  have u := pow_le_pow_left₀ (abs_nonneg _) w 2
  rw [sq_abs] at u
  unfold floor slow at *
  field_simp at u ⊢
  linarith only [u]

theorem Box.ahead_pos (p : Box L A q K) (o : |σ|=1) (v : σ*c=ε)
    (a : 0<ε) (r : ε≤A) (m : |b| *(L^3)^2 ≤ ε/4) :
    0<σ*(jet (launch b c) L).u ∧ floor L ε/2 ≤ ahead (jet (launch b c) L) b (slow L) := by
  obtain ⟨u,f⟩ := p.project o v a r m
  have g : |b| ≤ ε :=
    (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (n:=2) p.S)).trans
      (m.trans (by linarith only [a]))
  unfold ahead
  exact ⟨u,by linarith only [f,small_cost p.base g]⟩

structure Mark (x : PeriodicSupportProfile 1 b 0) (L R q : ℝ) : Prop extends Strip x L R q where
  tip : (jet x R).u=q

end

/-! ## A continuous readout for rotating initial conditions -/

section
open RadialTurns
variable {a b L t r s l h d c : ℝ} {u : PeriodicSupportProfile a b L}

variable {T A K ε m σ τ : ℝ} {x : PeriodicSupportProfile 1 b 0}

open Ray (Jet rate slow fade)
variable {q R : ℝ}

open Ray.Jet
variable {δ : ℝ} {y : ℝ → Jet} {z : Jet}

def readout (x : PeriodicSupportProfile 1 b 0) (r : ℝ) := (jet x (max 1 r)).u

theorem read {r : ℝ} (x : PeriodicSupportProfile 1 b 0) (p : 1000 ≤ r) : readout x r = (jet x r).u := by
  rw [readout,max_eq_right (by linarith : 1 ≤ r)]

theorem transfer {r : ℝ} (x : PeriodicSupportProfile 1 b 0) (p : 1000 ≤ r) {d : ℝ}
    (v : HasDerivAt (fun t => (jet x t).u ^ 2) d r) :
    HasDerivAt (fun t => readout x t ^ 2) d r := by
  apply v.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (by linarith : 1 < r)] with t ht
  simp only [readout,max_eq_right (show 1 ≤ t from le_of_lt ht)]

theorem readC {X : Type} [TopologicalSpace X] {c d r : X → ℝ}
    (u : Continuous c) (v : Continuous d) (s : Continuous r) :
    Continuous (fun t => readout (launch (c t) (d t)) (r t)) := by
  have h : Continuous (fun t => max 1 (r t)) := continuous_const.max s
  have e : ∀ t, max 1 (r t) ≠ 0 := fun t => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have k := h.pow 3
  obtain ⟨ka,va,fa,_⟩ := four u v k
  exact ((ka.div h e).add (va.div (h.pow 2) (fun t => pow_ne_zero _ (e t)))).add
    (fa.div k (fun t => pow_ne_zero _ (e t)))

end

/-! ## Regularity of the first-contact window -/

section
open RadialTurns
variable {a b L t r s l h d c : ℝ} {u : PeriodicSupportProfile a b L}

variable {T A K ε m σ τ : ℝ} {x : PeriodicSupportProfile 1 b 0}

open Ray (Jet rate slow fade)
variable {q R : ℝ}

open Ray.Jet
variable {δ : ℝ} {y : ℝ → Jet} {z : Jet}

def guide {X : Type} (B C : X → ℝ) (t : X) := readout (launch (B t) (C t))

namespace Box
variable (p : Box L A q K)
include p

theorem strip (u : |b|≤A) (v : |c|≤A) (w : |b|≤q/1000) (i : L≤R)
    (e : ∀ s ∈ Icc L R, |readout (launch b c) s| ≤ 2*q) :
    Strip (launch b c) L R q := by
  refine ⟨p.base,i,p.height,p.small,p.entry u v,w,?_⟩
  intro s hs
  rw [← read _ (p.base.trans hs.1)]
  exact e s hs

theorem begin_small (u : |b|≤A) (v : |c|≤A) : |readout (launch b c) L| < 2*q := by
  rw [read _ p.base]
  have a := p.height
  have m := (jet (launch b c) L).AE.trans ((jet (launch b c) L).EW.trans (p.entry u v))
  by_contra! f
  have e := pow_le_pow_left₀ (by positivity : 0 ≤ 2*q) f 2
  rw [sq_abs] at e
  unfold Ray.Jet.A at m
  linarith only [e,m,sq_pos_of_pos a]

theorem regular {X : Type} [TopologicalSpace X] {S : Set X} {B C D : X → ℝ}
    (k : IsCompact S) (u : Continuous B) (v : Continuous C) (r : Continuous D)
    (w : ∀ t ∈ S, |B t|≤A ∧ |C t|≤A ∧ |B t|≤q/1000 ∧ L ≤ D t) :
    Ray.Window.Regular (guide B C) L (2*q) D S := by
  refine ⟨readC (u.comp continuous_fst) (v.comp continuous_fst) continuous_snd,
    r,k,fun t h => (w t h).2.2.2,fun t h => p.begin_small (w t h).1 (w t h).2.1,?_⟩
  intro t f s hs j
  obtain ⟨a,b,d,_⟩ := w t f
  have z := p.strip a b d hs.1.1 hs.2.1
  have h := p.base.trans hs.1.1
  have i : |(jet (launch (B t) (C t)) s).u| = 2*q := by
    rw [← read _ h]
    exact hs.2.2.resolve_left j.ne
  obtain ⟨e,l,o⟩ := z.out i
  exact ⟨e,l,transfer _ h o⟩

end Box

end

/-! ## The signed output on the slope faces, uniformly in other parameters -/

section
open RadialTurns
variable {a b L t r s l h d c : ℝ} {u : PeriodicSupportProfile a b L}

variable {T A K ε m σ τ : ℝ} {x : PeriodicSupportProfile 1 b 0}

open Ray (Jet rate slow fade)
variable {q R : ℝ}

open Ray.Jet
variable {δ : ℝ} {y : ℝ → Jet} {z : Jet}

def allowance (L A q : ℝ) := min (min A (q/1000)) (A/4/(L^3)^2)
def threshold (L A q : ℝ) := max L (9*q^2*L^4/(floor L A/2))

def marked {X : Type} (B C D : X → ℝ) (S : Set X) (L q : ℝ) :=
  {t | t ∈ S ∧ Mark (launch (B t) (C t)) L (D t) q}

namespace Box
variable (p : Box L A q K)
include p

theorem allowed : 0<allowance L A q := by
  have g := p.one
  have a := p.cap
  have b := p.height
  unfold allowance
  positivity

theorem exit {X : Type} {B C D : X → ℝ} {t : X}
    (o : |σ|=1) (e : σ*C t=A)
    (u : |B t|≤allowance L A q) (v : |C t|≤A) (d : threshold L A q < D t)
    (h : Ray.Window.Hit (guide B C) L (2*q) D t r) :
    σ*guide B C t r = 2*q := by
  have l := p.one
  have a := p.cap
  obtain ⟨g,w⟩ := le_min_iff.mp u
  obtain ⟨b,f⟩ := le_min_iff.mp g
  have z := p.strip b v f h.1.1 h.2.1
  have y := (le_div_iff₀ (by positivity : 0<(L^3)^2)).mp w
  obtain ⟨k,s⟩ := p.ahead_pos o e a le_rfl y
  have j : 0 < floor L A/2 := by unfold floor; positivity
  have m : r < D t := (z.lifetime j s).trans_lt (max_lt_iff.mp d).2
  have i : 0 < σ*guide B C t r := by
    rw [guide,read _ (p.base.trans h.1.1)]
    exact z.orientation k (j.trans_le s)
  rw [← abs_of_pos i,abs_mul,o,one_mul]
  exact h.2.2.resolve_left m.ne

theorem target {X : Type} {B C D : X → ℝ} {S : Set X}
    (w : ∀ t ∈ S, |B t|≤allowance L A q ∧ |C t|≤A ∧ threshold L A q < D t) :
    Ray.Window.target (guide B C) L (2*q) D S q ⊆ marked B C D S L q := by
  intro t h
  obtain ⟨g,v,_⟩ := w t h.1
  obtain ⟨u,f⟩ := le_min_iff.mp (le_min_iff.mp g).1
  refine ⟨h.1,p.strip u v f h.2.1 h.2.2.1,?_⟩
  rw [← read _ (p.base.trans h.2.1)]
  exact h.2.2.2

end Box

end

/-! ## Common shooting principle without selecting a branch continuously -/

section
open RadialTurns
variable {a b L t r s l h d c : ℝ} {u : PeriodicSupportProfile a b L}

variable {T A K ε m σ τ : ℝ} {x : PeriodicSupportProfile 1 b 0}

open Ray (Jet rate slow fade)
variable {q R : ℝ}

open Ray.Jet
variable {δ : ℝ} {y : ℝ → Jet} {z : Jet}

open Ray.Cube
namespace Box
variable (e : Box L A q K)
include e

theorem shoot {ι : Type} [Fintype ι] {l r : Space ι} (w : l ≤ r) (key : ι)
    {B C D : Space ι → ℝ} (u : Continuous B) (v : Continuous C) (p : Continuous D)
    (box : ∀ t ∈ Icc l r, |B t|≤allowance L A q ∧ |C t|≤A ∧ threshold L A q < D t)
    (lo : ∀ t ∈ Icc l r, t key = l key → C t = -A)
    (hi : ∀ t ∈ Icc l r, t key = r key → C t = A)
    (F : Space ι → Space ι)
    (cont : ∀ i, i ≠ key → ContinuousOn (fun t => F t i) (marked B C D (Icc l r) L q))
    (lower : ∀ t ∈ marked B C D (Icc l r) L q, ∀ i, i ≠ key → t i = l i → F t i ≤ 0)
    (upper : ∀ t ∈ marked B C D (Icc l r) L q, ∀ i, i ≠ key → t i = r i → 0 ≤ F t i) :
    ∃ t ∈ marked B C D (Icc l r) L q, ∀ i, i ≠ key → F t i = 0 := by
  have g := e.regular isCompact_Icc u v p (by
    intro t j
    obtain ⟨b,c,d⟩ := box t j
    obtain ⟨y,z⟩ := le_min_iff.mp (le_min_iff.mp b).1
    exact ⟨y,c,z,(max_lt_iff.mp d).1.le⟩)
  have sub := e.target box
  have hq : |q| < 2*q := by rw [abs_of_pos e.height]; linarith [e.height]
  obtain ⟨t,h,i⟩ := Ray.Window.shooting w key g hq (by
    intro t j f s h
    obtain ⟨a,b,c⟩ := box t j
    have m := e.exit (σ := -1) (by norm_num) (by rw [lo t j f];ring) a b c h
    linarith only [m,e.height]) (by
    intro t j f s h
    obtain ⟨a,b,c⟩ := box t j
    have m := e.exit (σ := 1) (by norm_num) (by rw [hi t j f];ring) a b c h
    linarith only [m,e.height]) F (fun i j => (cont i j).mono sub)
    (fun t h => lower t (sub h)) (fun t h => upper t (sub h))
  exact ⟨t,sub h,i⟩

theorem depart (v : |b|≤allowance L A q) (r : threshold L A q<R) :
    ∃ c : ℝ, |c|≤A ∧ Mark (launch b c) L R q := by
  let a : Space Unit := fun _ => -A
  let d : Space Unit := fun _ => A
  have w : a ≤ d := fun _ => neg_le_self e.cap.le
  have m (t : Space Unit) (h : t ∈ Icc a d) : |t ()| ≤ A :=
    abs_le.mpr ⟨h.1 (),h.2 ()⟩
  obtain ⟨t,j,_⟩ := e.shoot w () (B := fun _ => b) (C := fun t => t ()) (D := fun _ => R)
    continuous_const (continuous_apply _) continuous_const (fun t h => ⟨v,m t h,r⟩)
    (fun _ _ h => h) (fun _ _ h => h) (fun _ _ => 0) (fun _ _ => continuousOn_const)
    (fun _ _ _ _ _ => le_rfl) (fun _ _ _ _ _ => le_rfl)
  exact ⟨_,m t j.1,j.2⟩

end Box

end

end Spiral

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Spiral.Strip.orientation
#print axioms ClosedSimilarity.Limits.Spiral.Strip.lifetime
#print axioms ClosedSimilarity.Limits.Spiral.Box.ahead_pos
#print axioms ClosedSimilarity.Limits.Spiral.readC
#print axioms ClosedSimilarity.Limits.Spiral.Box.regular
#print axioms ClosedSimilarity.Limits.Spiral.Box.allowed
#print axioms ClosedSimilarity.Limits.Spiral.Box.exit
#print axioms ClosedSimilarity.Limits.Spiral.Box.target
#print axioms ClosedSimilarity.Limits.Spiral.Box.shoot
#print axioms ClosedSimilarity.Limits.Spiral.Box.depart
