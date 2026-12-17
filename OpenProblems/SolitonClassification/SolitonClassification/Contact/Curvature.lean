import SolitonClassification.Contact.Stress
import SolitonClassification.ArcCriterion

/-! A scale box and quadratic counts for inflections and stationary curvature. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace ClosedSimilarity.ShapeMoments.Contact
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

section

open Shooting
variable {m : Marked} {A : ℝ} {p : Signature}

structure Box (m : Marked) (A : ℝ) : Prop where
  anchor : m.Anchored
  one : 1≤A
  rot : |m.rot|≤A^4
  k : ∀ s, |m.curve.k s|≤A
  v : ∀ s, |m.curve.v s|≤A^2
  u : ∀ s, |m.along s|≤A^3
  w : ∀ s, |m.across s|≤A^3

theorem box (h : m.Anchored) (r : m.Reduced) (q : m.curve.period≤A) : Box m A := by
  have l := m.curve.period_pos
  have p : 1≤m.curve.period := by nlinarith only [l,length_sq h]
  have f : m.curve.period^2≤A^2 := pow_le_pow_left₀ l.le q 2
  have g : m.curve.period^3≤A^3 := pow_le_pow_left₀ l.le q 3
  have j : A^2≤A^4 := pow_le_pow_right₀ (p.trans q) (by decide)
  refine ⟨h,p.trans q,?_,fun s => (k_cap h s).trans q,?_,?_,fun s => (across h r s).trans g⟩
  · linarith only [pitch h r,f,j,sq_nonneg m.curve.period]
  · intro s
    linarith only [(bending_bound h s).2,f,sq_nonneg m.curve.period]
  · intro s
    linarith only [along h r s,g,pow_pos l 3]

theorem terms (z : Box m A) (s : ℝ) :
    |1-m.curve.k s^4/2-3*m.curve.v s^2|≤12*A^4 ∧
    |2-5/2*m.curve.k s^4+m.curve.k s*m.across s-3*m.curve.v s^2|≤12*A^4 ∧
    |m.along s|≤12*A^3 ∧ |m.along s-11*m.curve.k s*m.curve.v s|≤12*A^3 ∧
    |5/2*m.curve.k s^2|≤3*A^2 := by
  have a := zero_lt_one.trans_le z.one
  have l := one_le_pow₀ (n:=4) z.one
  have e : m.curve.k s^2≤A^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (z.k s) 2
  have f : m.curve.k s^4≤A^4 := by
    linarith only [pow_le_pow_left₀ (sq_nonneg _) e 2]
  have g : m.curve.v s^2≤A^4 := by
    have j := pow_le_pow_left₀ (abs_nonneg _) (z.v s) 2
    rw [sq_abs] at j
    linarith only [j]
  have j : |m.curve.k s*m.curve.v s|≤A^3 := by
    rw [abs_mul,show A^3=A*A^2 by ring]
    exact mul_le_mul (z.k s) (z.v s) (abs_nonneg _) a.le
  have y : |m.curve.k s*m.across s|≤A^4 := by
    rw [abs_mul,show A^4=A*A^3 by ring]
    exact mul_le_mul (z.k s) (z.w s) (abs_nonneg _) a.le
  obtain ⟨u,w⟩ := abs_le.mp (z.u s)
  obtain ⟨b,c⟩ := abs_le.mp y
  obtain ⟨d,t⟩ := abs_le.mp j
  refine ⟨?_,?_,?_,?_,?_⟩ <;> rw [abs_le] <;> constructor <;>
    linarith only [l,e,f,g,u,w,b,c,d,t,sq_nonneg (m.curve.v s),sq_nonneg (m.curve.k s),
      pow_pos a 3,pow_nonneg (sq_nonneg (m.curve.k s)) 2]

def kJet (z : Box m A) : Jet A where
  f := m.curve.k
  g := m.curve.v
  h := Shooting.second m
  k := m.jerk
  l := fourth m
  df := m.curve.dk
  dg := m.v_rate
  dh := m.jerk_rate
  dk := fourth_rate m
  cont := fourth_cont m
  pos := zero_lt_one.trans_le z.one
  law s := by
    obtain ⟨a,_,b,_,c⟩ := terms z s
    convert law (f:=m.curve.k s) (g:=m.curve.v s) (h:=Shooting.second m s) a b c using 2
    unfold fourth
    rw [z.anchor.scale]
    ring

def vJet (z : Box m A) : Jet A where
  f := m.curve.v
  g := Shooting.second m
  h := m.jerk
  k := fourth m
  l := fifth m
  df := m.v_rate
  dg := m.jerk_rate
  dh := fourth_rate m
  dk := fifth_rate m
  cont := fifth_cont m
  pos := zero_lt_one.trans_le z.one
  law s := by
    obtain ⟨_,a,_,b,c⟩ := terms z s
    unfold fifth
    rw [z.anchor.scale,mul_one]
    exact law a b c

theorem quadratic (l : 0<p 0) (e : residualSq p=0) (n : ¬equilibrium p)
    {M : ℝ} (d : p 0≤M) :
    (stationary p).encard ≤ (↑(Jet.limit M M) : ℕ∞) ∧
    (inflections p).encard ≤ (↑(Jet.limit M M) : ℕ∞) := by
  obtain ⟨m,h,rfl⟩ := realizes l e
  have c := mt (equilibrium_iff h).mpr n
  have a := box h (fun u => (c u).elim) d
  have v : ¬∀ s, (vJet a).f s=0 := mt flat_iff_v.mpr c
  have k : ¬∀ s, (kJet a).f s=0 := by
    intro t
    exact c (fun s => (t s).trans (t 0).symm)
  unfold stationary inflections
  rw [from_anchor h]
  constructor
  · apply le_trans _ ((vJet a).bounded_roots v M)
    exact encard_mono (fun _ r => ⟨⟨r.1.1,r.1.2.trans d⟩,r.2⟩)
  · apply le_trans _ ((kJet a).bounded_roots k M)
    exact encard_mono (fun _ r => ⟨⟨r.1.1,r.1.2.trans d⟩,r.2⟩)

end

end ClosedSimilarity.ShapeMoments.Contact
