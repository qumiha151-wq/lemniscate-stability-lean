import LengthGrowth.LongChords.ZeroBands

/-! # The finite terms on an actual flow in the common clock -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

namespace LengthGrowth.LongChords.Recovery.Material.Zero

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open PhaseLimit Planar Average
variable {δ θ β ρ u₀ v₀ B : ℝ} {f g F₀ F₁ F₂ P₁ P₂ : ℝ → ℝ}

namespace Cap

variable {w : ℝ} {V Z L R₁ : ℝ → ℝ}

variable {n j : ℝ → ℝ} {F G U W H : ℝ → ℝ → ℝ} {D₀ : Set ℝ}

variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {τ μ : ℝ → ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {z₁ : Cohort ps c} {J : Projection}
open Angular

def lossRate (p : Flow T K M) (s : ℝ) :=
  -(dataAt p (p.phys s)).density.loss*p.alpha s

theorem cmass (a : SmoothStart p) :
    ContinuousOn (sampleMass p) unitSeg :=
  (path a).cm.comp_continuousOn p.lipschitz.1.continuousOn

theorem closs (a : SmoothStart p) :
    ContinuousOn (lossRate p) unitSeg :=
  ((path a).cl.comp_continuousOn p.lipschitz.1.continuousOn).neg.mul p.alpha_ct

theorem mass_pos (p : Flow T K M) (s) : 0<sampleMass p s :=
  (dataAt p (p.phys s)).density.mp

theorem dmass (a : SmoothStart p) (i : s∈Ioo (0:ℝ) 1) :
    HasDerivAt (sampleMass p) (lossRate p s) s :=
  ((path a).mass_change (p.inside i).1).comp s (p.derivative i)

theorem clocked {E : Type*} [TopologicalSpace E] {F : ℝ → ℝ → E}
    (p : Flow T K M) (i : Continuous (Function.uncurry F)) :
    ContinuousOn (Function.uncurry (fun s => F (p.phys s))) (unitSeg ×ˢ univ) :=
  i.comp_continuousOn ((p.lipschitz.1.continuousOn.comp continuousOn_fst
    (fun _ t => t.1)).prodMk continuousOn_snd)

def motion (z₁ : Cohort ps c) (J : Projection) (n : ℕ) (s x : ℝ) :=
  z₁.U J n s x*(ps n).alpha s

theorem position_ct (z₁ : Cohort ps c) (J) (n) :
    ContinuousOn (Function.uncurry (z₁.X J n)) (unitSeg ×ˢ univ) :=
  clocked _ (z₁.co J n).family.joint

theorem motion_ct (z₁ : Cohort ps c) (J) (n) :
    ContinuousOn (Function.uncurry (motion z₁ J n)) (unitSeg ×ˢ univ) :=
  (clocked (ps n) (z₁.co J n).family.jointU).mul
    ((ps n).alpha_ct.comp continuousOn_fst (fun _ t => t.1))

theorem actual_run (z₁ : Cohort ps c) (n : ℕ) :
    Run (sampleMass (ps n)) (lossRate (ps n)) (z₁.X first n) (z₁.X second n)
      (motion z₁ first n) (motion z₁ second n) :=
  ⟨cmass (z₁.smooth n),fun s _ => mass_pos _ s,closs (z₁.smooth n),
    position_ct z₁ _ _,position_ct z₁ _ _,motion_ct z₁ _ _,motion_ct z₁ _ _,
    fun _ i => dmass (z₁.smooth n) i,
    fun _ i x => ((z₁.co first n).family.material _ trivial x).comp _ ((ps n).derivative i),
    fun _ i x => ((z₁.co second n).family.material _ trivial x).comp _ ((ps n).derivative i)⟩
end Cap

end

/-! ## Continuity of the finite pressure, charge and regular velocity -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open PhaseLimit Planar Average
variable {δ θ β ρ u₀ v₀ B : ℝ} {f g F₀ F₁ F₂ P₁ P₂ : ℝ → ℝ}

namespace Cap

variable {w : ℝ} {V Z L R₁ : ℝ → ℝ}

variable {n j : ℝ → ℝ} {F G U W H : ℝ → ℝ → ℝ} {D₀ : Set ℝ}

variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {τ μ : ℝ → ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {z₁ : Cohort ps c} {J : Projection}
open Angular

def driftAt (a : SmoothStart p) (s x : ℝ) :=
  let t := p.phys s
  forcing (stretch a t) (liftForce a t) ((path a).read (fun r => (dataAt p r).u) t)
    (scale K) x

def pressure (a : SmoothStart p) (s x : ℝ) := p.alpha s*driftAt a s x

def paid (a : SmoothStart p) (s x : ℝ) := p.alpha s*fuel a s x

theorem force_ct (a : SmoothStart p) : Continuous (Function.uncurry (liftForce a)) :=
  (path a).read_ct (X:=fun t => (dataAt p t).f) (Cubic.joint a first).cf

theorem alpha_mul (a : ContinuousOn (Function.uncurry F) (unitSeg ×ˢ univ))
    (p : Flow T K M) :
    ContinuousOn (Function.uncurry (fun s x => p.alpha s*F s x)) (unitSeg ×ˢ univ) :=
  (p.alpha_ct.comp continuousOn_fst fun _ t => t.1).mul a

theorem paid_ct (a : SmoothStart p) :
    ContinuousOn (Function.uncurry (paid a)) (unitSeg ×ˢ univ) :=
  alpha_mul (F:=fuel a) ((clocked p (stretch_ct a)).mul ((clocked p (force_ct a)).pow 2)) p

theorem pressure_ct (a : SmoothStart p) :
    ContinuousOn (Function.uncurry (pressure a)) (unitSeg ×ˢ univ) := by
  have f := force_ct a
  have u := (path a).read_ct (X:=fun t => (dataAt p t).u) (Cubic.joint a first).cu
  apply alpha_mul (F:=driftAt a)
  exact (clocked p (stretch_ct a)).mul (((clocked p f).pow 2).sub
    ((continuousOn_const.mul (clocked p u)).mul (clocked p f)))

theorem loss_eq (a : SmoothStart p) (s) : lossRate p s= -total (pressure a s) := by
  have r : total (driftAt a s)=(dataAt p (p.phys s)).density.loss :=
    (dataAt p (p.phys s)).forcing_total ((path a).offset _)
  unfold pressure lossRate
  rw [total_scale,r]
  ring

def source (a : SmoothStart p) (J : Projection) (t x : ℝ) :=
  let i := path a
  let u := i.read (fun t => (dataAt p t).u) t
  let b := i.read (fun t => (dataAt p t).p) t
  let v := i.read (fun t => (lane p J t).T) t
  let w := i.read (fun t => (lane p J t).N) t
  (-(stretch a t x*((3*bend u x+scale K^2)*w x+2*b x*v x)*liftForce a t x)/
    (dataAt p t).density.mass)

theorem source_ct (a : SmoothStart p) (J : Projection) :
    Continuous (Function.uncurry (source a J)) := by
  have i := Cubic.joint a J
  have u := (path a).read_ct (X:=fun t => (dataAt p t).u) i.cu
  have b := (path a).read_ct (X:=fun t => (dataAt p t).p) i.cp
  have v := (path a).read_ct (X:=fun t => (lane p J t).T)
    (J.L.continuous.comp (a.continuous tangent fun c => c.tangent_joint_smooth.continuousOn))
  have w := (path a).read_ct (X:=fun t => (lane p J t).N)
    (J.L.continuous.comp (a.continuous normal fun c => c.normal_joint_smooth.continuousOn))
  have y : Continuous (fun z : ℝ × ℝ => (dataAt p z.1).density.mass) :=
    (path a).cm.comp continuous_fst
  exact (((stretch_ct a).mul ((((continuous_const.mul ((u.pow 2).div_const 2)).add
    continuous_const).mul w).add ((continuous_const.mul b).mul v))).mul
      (force_ct a)).neg.div y (fun _ => (Density.mp _).ne')

theorem finite_ct (z₁ : Cohort ps c) (J) (n) :
    ContinuousOn (Function.uncurry (finiteR z₁ J n)) (unitSeg ×ˢ univ) := by
  apply (alpha_mul (clocked (ps n) (source_ct (z₁.smooth n) J)) (ps n)).congr
  rintro ⟨s,x⟩ ⟨i,_⟩
  rw [Function.uncurry_apply_pair,finite_eq z₁ J n i]
  rfl
end Cap

end

/-! ## Finite terms on the time and scale rectangle -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open PhaseLimit Planar Average
variable {δ θ β ρ u₀ v₀ B : ℝ} {f g F₀ F₁ F₂ P₁ P₂ : ℝ → ℝ}

namespace Cap

variable {w : ℝ} {V Z L R₁ : ℝ → ℝ}

variable {n j : ℝ → ℝ} {F G U W H : ℝ → ℝ → ℝ} {D₀ : Set ℝ}

variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {τ μ : ℝ → ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {z₁ : Cohort ps c} {J : Projection}
open Angular

namespace Finite
variable (z₂ : Cohort ps c)

def energy (k d : ℝ) (n : ℕ) :=
  score k d (sampleMass (ps n)) (z₂.X first n) (z₂.X second n)

def derivative (k d : ℝ) (n : ℕ) :=
  update k d (sampleMass (ps n)) (lossRate (ps n)) (z₂.X first n) (z₂.X second n)
    (motion z₂ first n) (motion z₂ second n)

def boundary (k d : ℝ) (n : ℕ) (s) := book k d (sampleMass (ps n) s)
  (z₂.X first n s) (z₂.X second n s) (pressure (z₂.smooth n) s)

def test (k d : ℝ) (n : ℕ) (s h) := weight k d (sampleMass (ps n) s)
  (z₂.X first n s) (z₂.X second n s) h

def loss (k d : ℝ) (n : ℕ) (s h) := pair (test z₂ k d n s h) (paid (z₂.smooth n) s)

def action (k d : ℝ) (n : ℕ) (s h) := total (push k d (sampleMass (ps n) s)
  (z₂.X first n s) (z₂.X second n s) h (finiteR z₂ first n s) (finiteR z₂ second n s))

theorem boundary_ct (l : 0<k) (e : 0<d) (n : ℕ) :
    ContinuousOn (Function.uncurry (boundary z₂ k d n)) (unitSeg ×ˢ Ioi 0) := by
  have t := actual_run z₂ n
  exact (t.slab.accounts (t.slab.loaded (Run.lift t.cy)) l e
    (Run.lift (pressure_ct (z₂.smooth n)))).1

theorem loss_ct (l : 0<k) (e : 0<d) (n : ℕ) :
    ContinuousOn (Function.uncurry (loss z₂ k d n)) (unitSeg ×ˢ Ioi 0) := by
  have t := actual_run z₂ n
  exact (t.slab.accounts (t.slab.loaded (Run.lift t.cy)) l e
    (Run.lift (paid_ct (z₂.smooth n)))).2

theorem action_ct (l : 0<k) (e : 0<d) (n : ℕ) :
    ContinuousOn (Function.uncurry (action z₂ k d n)) (unitSeg ×ˢ Ioi 0) := by
  have t := actual_run z₂ n
  have r := t.slab.loaded (Run.lift t.cy)
  have u := t.slab.loaded (Run.lift (finite_ct z₂ first n))
  have v := t.slab.loaded (Run.lift (finite_ct z₂ second n))
  exact ctotal (F:=fun z : ℝ × ℝ => push k d (sampleMass (ps n) z.1)
    (z₂.X first n z.1) (z₂.X second n z.1) z.2 (finiteR z₂ first n z.1)
      (finiteR z₂ second n z.1))
    (t.slab.longer.push_ct r.longer u.longer v.longer l e continuousOn_snd)
end Finite
end Cap

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.actual_run
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.pressure_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.finite_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.Finite.action_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.Finite.loss_ct
