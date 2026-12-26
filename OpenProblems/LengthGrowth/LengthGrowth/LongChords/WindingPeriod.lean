import LengthGrowth.LongChords.StressFrequency

/-! # Winding along the flow and the positive limit period -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace LengthGrowth
namespace LongChords

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Oscillation
open Planar
variable {β T P₀ : ℝ} {U₀ : ℝ → ℝ}
namespace Rotor
open OscillatorMean
variable {r φ v₀ ν p : ℝ → ℝ}

variable {ι : Type} [TopologicalSpace ι] [PreconnectedSpace ι]

theorem no_jump (w : ι → ℝ) (r : Continuous w) (h : ∀ x,∃ n : ℤ,w x=n*period)
    {x y : ι} : w x≤w y := by
  by_contra! e
  obtain ⟨n,i⟩ := h y
  obtain ⟨m,j⟩ := h x
  rw [i,j] at e
  have l : n<m := Int.cast_lt.mp (lt_of_mul_lt_mul_right e length.le)
  have k : (n:ℝ)+1≤m := by exact_mod_cast (show n+1≤m by omega)
  have p : ((n:ℝ)+1/2)*period∈Icc (w y) (w x) := by
    rw [i,j]
    exact ⟨mul_le_mul_of_nonneg_right (by linarith) length.le,
      mul_le_mul_of_nonneg_right (by linarith only [k]) length.le⟩
  obtain ⟨z,_,v⟩ := isPreconnected_univ.intermediate_value (mem_univ y) (mem_univ x) r.continuousOn p
  obtain ⟨d,a⟩ := h z
  rw [a] at v
  have b := mul_right_cancel₀ length.ne' v
  have o : n<d := Int.cast_lt.mp (show (n:ℝ)<d by linarith only [b])
  have u : (n:ℝ)+1≤d := by exact_mod_cast (show n+1≤d by omega)
  linarith only [b,u]

variable {T₁ : ι → ℝ} (s₁ : ∀ i,State (T₁ i) ε)

theorem simultaneous (t : Continuous T₁)
    (a : Continuous fun z : ι × ℝ => (s₁ z.1).u z.2)
    (b : Continuous fun z : ι × ℝ => (s₁ z.1).p z.2)
    (c : Continuous fun z : ι × ℝ => (s₁ z.1).force z.2)
    (x : ι) : ∃ n : ℤ,∀ i,(s₁ i).advance=n*period := by
  have r : Continuous fun z : ι × ℝ => (s₁ z.1).root z.2 :=
    ((((a.pow 2).div_const 2).pow 2).add (b.pow 2)).sqrt.sqrt
  have k : Continuous fun z : ι × ℝ => (s₁ z.1).mark z.2 :=
    a.div r (fun z => ((s₁ z.1).positive _).ne')
  have f : Continuous (Function.uncurry (fun i => (s₁ i).frequency)) :=
    (r.div_const _).sub ((k.mul c).div (continuous_const.mul (r.pow 2))
      (fun z => (mul_pos (by norm_num : (0:ℝ)<2) (sq_pos_of_pos ((s₁ z.1).positive _))).ne'))
  have d : Continuous fun i => (s₁ i).advance :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous f t
  have e (i j) : (s₁ i).advance≤(s₁ j).advance :=
    no_jump _ d (fun t => (s₁ t).winding)
  obtain ⟨n,l⟩ := (s₁ x).winding
  exact ⟨n,fun i => (le_antisymm (e i x) (e x i)).trans l⟩

end Rotor
end Oscillation
end Recovery

end

/-! ## A single winding along the whole physical time slab -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Oscillation
open Planar
variable {β T P₀ : ℝ} {U₀ : ℝ → ℝ}
namespace Rotor
open OscillatorMean
variable {r φ v₀ ν p : ℝ → ℝ}

/-- Physical time ranges over [0,T]. The arclength interval has variable length. -/
structure Track (T ε c C : ℝ) where
  duration : 0<T
  lower : 0<c
  span : Icc (0:ℝ) T → ℝ
  state : ∀ i,State (span i) ε
  length : ∀ i,span i∈Icc c C
  radius : ∀ i x,(state i).root x∈Icc c C
  inv : ∀ i x,1/(state i).root x≤C
  ct : Continuous span
  cu : Continuous fun z : Icc (0:ℝ) T × ℝ => (state z.1).u z.2
  cp : Continuous fun z : Icc (0:ℝ) T × ℝ => (state z.1).p z.2
  cf : Continuous fun z : Icc (0:ℝ) T × ℝ => (state z.1).force z.2
namespace Track
variable (tr : Track T ε c C)

def size (i : Icc (0:ℝ) T) := ∫ x in 0..tr.span i,(tr.state i).root x

theorem total_bounds (i) : tr.size i∈Icc (c^2) (C^2) := by
  have a := (tr.state i).len
  have r := (tr.state i).cr.intervalIntegrable 0 (tr.span i) (μ:=volume)
  have m := intervalIntegral.integral_mono_on a.le (f:=fun _ => c)
    intervalIntegrable_const r (fun x _ => (tr.radius i x).1)
  have n := intervalIntegral.integral_mono_on a.le (g:=fun _ => C)
    r intervalIntegrable_const (fun x _ => (tr.radius i x).2)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at m n
  obtain ⟨l,k⟩ := tr.length i
  exact ⟨le_trans (by rw [sq];exact mul_le_mul_of_nonneg_right l tr.lower.le) m,
    n.trans (by rw [sq];exact mul_le_mul_of_nonneg_right k (a.le.trans k))⟩

theorem turns : ∃ n : ℤ,∀ i,(tr.state i).advance=n*period := by
  let : PreconnectedSpace (Icc (0:ℝ) T) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  exact simultaneous tr.state tr.ct tr.cu tr.cp tr.cf ⟨0,left_mem_Icc.mpr tr.duration.le⟩

def number := tr.turns.choose

theorem estimate (o : Bounds C) (i) :
    |tr.size i-ε*(tr.number*period)|≤ε*C^3*√(C*(tr.state i).loss) := by
  rw [number,←tr.turns.choose_spec i]
  exact (tr.state i).integral o (tr.length i).2 (tr.inv i)

end Track

end Rotor
end Oscillation
end Recovery

end

/-! ## Selecting a time of bounded dissipation -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Oscillation
open Planar
variable {β T P₀ : ℝ} {U₀ : ℝ → ℝ}
namespace Rotor
open OscillatorMean
variable {r φ v₀ ν p : ℝ → ℝ}
namespace Track
variable (tr : Track T ε c C)

def Paid (b : ℝ) : Prop := ∃ d : ℝ → ℝ,IntervalIntegrable d volume 0 T ∧
  (∀ i : Icc (0:ℝ) T,d i=(tr.state i).loss) ∧ (∫ x in 0..T,d x)≤b

theorem pick (h : tr.Paid b) : ∃ i,(tr.state i).loss≤(b+1)/T := by
  obtain ⟨d,j,l,r⟩ := h
  by_contra! e
  have k : 0<T := tr.duration
  have u := intervalIntegral.integral_mono_on k.le (f:=fun _ => (b+1)/T)
    intervalIntegrable_const j (fun x h => (e ⟨x,h⟩).le.trans (l ⟨x,h⟩).symm.le)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_div_cancel₀ _ k.ne'] at u
  linarith only [u,r]

def quantum := ε*(tr.number*period)

theorem energy_slice (h : tr.Paid b) (o : Bounds C) :
    ∃ x∈Icc (c^2) (C^2),|tr.quantum-x|≤ε*C^3*√(C*((b+1)/T)) := by
  obtain ⟨i,l⟩ := tr.pick h
  have e := (tr.state i).scale
  have k := zero_le_one.trans o.basic
  refine ⟨tr.size i,tr.total_bounds i,?_⟩
  rw [abs_sub_comm]
  exact (tr.estimate o i).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left l k)) (by positivity))

end Track
end Rotor
end Oscillation
end Recovery

end

/-! ## The positive subsequential period of the phase coordinate -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Oscillation
open Planar
variable {β T P₀ : ℝ} {U₀ : ℝ → ℝ}
namespace Rotor
open OscillatorMean
variable {r φ v₀ ν p : ℝ → ℝ}

variable {freq : ℕ → ℝ} (seq : ∀ i,Track T (freq i) c C)

theorem period_limit (o : Bounds C) (d : ∀ i,(seq i).Paid b)
    (e : Tendsto freq atTop (𝓝 0)) :
    ∃ P : ℝ,0<P ∧ ∃ j : ℕ → ℕ,StrictMono j ∧
      Tendsto (fun i => mean*(seq (j i)).quantum) atTop (𝓝 P) := by
  choose X m v using fun i => (seq i).energy_slice (d i) o
  obtain ⟨r,u,j,h,g⟩ := isCompact_Icc.tendsto_subseq m
  have pos := (seq 0).lower
  have k : Tendsto (fun i => (seq i).quantum-X i) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    exact squeeze_zero (fun _ => abs_nonneg _) v
      (by simpa using (e.mul_const (C^3)).mul_const (√(C*((b+1)/T))))
  have a := (k.comp h.tendsto_atTop).add g
  simp only [Function.comp_def,sub_add_cancel,zero_add] at a
  exact ⟨mean*r,mul_pos cycle.mean_pos ((sq_pos_of_pos pos).trans_le u.1),j,h,a.const_mul mean⟩

theorem bounded_loss_limit (o : Bounds C) (e : Tendsto freq atTop (𝓝 0))
    (i : ℕ → Icc (0:ℝ) T) (d : ∀ j,((seq j).state (i j)).loss≤b)
    {P : ℝ} (p : Tendsto (fun j => mean*(seq j).quantum) atTop (𝓝 P)) :
    Tendsto (fun j => mean*(seq j).size (i j)) atTop (𝓝 P) := by
  have a := zero_le_one.trans o.basic
  have k : Tendsto (fun j => (seq j).size (i j)-(seq j).quantum) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero (fun _ => abs_nonneg _)
      (fun j => ((seq j).estimate o (i j)).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (d j) a))
          (mul_nonneg (((seq j).state (i j)).scale.le) (pow_nonneg a 3))))
    simpa using (e.mul_const (C^3)).mul_const (√(C*b))
  simpa only [mul_sub,sub_add_cancel,mul_zero,zero_add] using (k.const_mul mean).add p

end Rotor
end Oscillation
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Rotor.simultaneous
#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Rotor.Track.turns
#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Rotor.Track.estimate
#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Rotor.Track.energy_slice
#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Rotor.period_limit
#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Rotor.bounded_loss_limit
