import LengthGrowth.TwoEnds.PairedRates

/-! # Uniform pair of weighted endpoint variations along both continuous traces -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open Join Quarter Cut Closing
open Real
open LengthGrowth.Inflections
namespace Motion

variable {a : Profile} {R m l w A B C η s t : ℝ} {n : ℤ}
variable {u v : ℝ → ℝ} {d : LowJet}

variable {L : ℝ → ℝ}

variable {Y : Fields} {f : ℝ → LowJet}

structure PairGamma (a : Profile) (R l m η C : ℝ) where
  T : PairFields →L[ℝ] Speeds
  bound : ‖T‖ ≤ C * sqrt R
  path : ∀ {Y : PairFields} {f g : ℝ → LowJet}, Follows Y.1 f → Follows Y.2 g →
    Continuous (fun t => loadRates a l m η t (f t,g t)) ∧
      traceSpeed (T Y) =ᵐ[half] fun t => loadRates a l m η t (f t,g t)

theorem gamma_pairs (h : Matching.Front a) (k : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R, 1 ≤ R → ∀ l m, l ∈ Icc 1 (2*R) → m ∈ Icc 1 (2*R) →
      Nonempty (PairGamma a R l m η C) := by
  obtain ⟨B,b,q⟩ := speed_maps h k
  refine ⟨2*B,by positivity,fun R r l m p e => ?_⟩
  obtain ⟨P⟩ := q l p.1
  obtain ⟨Q⟩ := q m e.1
  exact ⟨pairRate P Q,pair_bound P Q b r p.2 e.2,pair_path P Q⟩

theorem loadRates_eq (ht : 0 ≤ t) (x : Paths) :
    loadRates a l m η t x = exp (-(η/2)*t) •
      velocities a (lengthAt l a.w t) (lengthAt m a.w t) x := by
  simp [loadRates,speed,fade,max_eq_left ht,velocities,Prod.smul_mk]

theorem gamma_scale (h : Matching.Front a) (p : 1 ≤ l) (r : ℝ) (d : LowJet) :
    gamma a l (r • d) = (r:ℂ)*gamma a l d := by
  obtain ⟨_,_,q⟩ := gamma_family h
  obtain ⟨V⟩ := q (fun _ => l) continuous_const (fun _ => p)
  rw [← V.formula 0 (r • d),← V.formula 0 d]
  exact (V.T 0).restrictScalars ℝ |>.map_smul r d |>.trans Complex.real_smul

theorem physical_rates (h : Matching.Front a) (p : 1 ≤ l) (q : 1 ≤ m)
    (ht : 0 ≤ t) (x : Paths) :
    fade η t • loadRates a l m η t x =
      velocities a (lengthAt l a.w t) (lengthAt m a.w t) (exp (-η*t) • x) := by
  have hw : 0 ≤ a.w := by linarith [h.freq.1]
  have b : fade η t * exp (-(η/2)*t) = exp (-η*t) := by
    rw [fade,max_eq_left ht,← exp_add]
    congr 1
    ring
  rw [loadRates_eq ht,smul_smul,b]
  simp only [velocities,gamma_scale h (p.trans (length_min hw l t)),
    gamma_scale h (q.trans (length_min hw m t)),Complex.re_ofReal_mul,Prod.smul_mk,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_neg]

end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.gamma_pairs
#print axioms LengthGrowth.TwoEnds.Motion.loadRates_eq
#print axioms LengthGrowth.TwoEnds.Motion.physical_rates
