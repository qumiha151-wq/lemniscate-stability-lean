import LengthGrowth.LongChords.ZeroSlab

/-! # Integral estimates for both endpoints of a chord -/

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

variable {w₁ w₂ : Axis K ε m}

theorem loopX (w₁ : Axis K ε m) : Loop w₁.X := by
  refine ⟨fun x => (w₁.dx x).differentiableAt,?_,w₁.loop⟩
  rw [show deriv w₁.X=fun x => w₁.g x*w₁.T x from funext fun x => (w₁.dx x).deriv]
  exact w₁.cg.mul w₁.ct

theorem loopU (w₁ : Axis K ε m) : Loop w₁.U₁ :=
  ⟨fun x => (w₁.dU x).differentiableAt,w₁.cU₁,
    fun x => by simp only [Axis.U₁,w₁.pu x,w₁.pt x,w₁.pf x]⟩

theorem loopQ (w₁ : Axis K ε m) (β : ℝ) : Loop (fun x => β*w₁.q x) := by
  have s (x) := (w₁.dq x).const_mul β
  refine ⟨fun x => (s x).differentiableAt,?_,fun x => by rw [w₁.pq x]⟩
  rw [show deriv (fun x => β*w₁.q x)=fun x => β*deriv w₁.q x from funext fun x => by
    rw [(s x).deriv,(w₁.dq x).deriv]]
  exact continuous_const.mul w₁.cq

theorem drift_deriv (w₁ : Axis K ε m) (β x) :
    deriv (fun x => β*w₁.q x) x=((β*w₁.drift x)-total (fun y => β*w₁.drift y))/m := by
  rw [((w₁.dq x).const_mul β).deriv,total_scale]
  unfold Axis.drift
  ring

theorem force_space (l : 0<k) (e : 0<d) (p : Loop f) (q : Loop g) (m h x) :
    HasDerivAt (force k d m f g h)
      (linear k d (rate m h f x) (rate m h g x) (rate m h (deriv f) x) (rate m h (deriv g) x)) x :=
  dgrad l e (rate_space p m h x) (rate_space q m h x)

theorem linear_ct (l : 0<k) (e : 0<d) (p : Continuous f) (q : Continuous g)
    (v : Continuous V) (z : Continuous Z) :
    Continuous (fun x => linear k d (f x) (g x) (V x) (Z x)) := by
  have a := csize (a:=fun _ => d) continuous_const p q
  have t : Continuous (fun x => tang k (size d (f x) (g x))) :=
    continuous_iff_continuousAt.mpr fun x =>
      ((dtang l (size_pos e (f x) (g x))).continuousAt.tendsto.comp (a.tendsto x))
  have b : Continuous (fun x => PhaseLimit.second k (size d (f x) (g x))) := by
    unfold PhaseLimit.second
    have r := a.sqrt
    exact (continuous_const.add ((continuous_const.mul continuous_const).mul r)).neg.div
      ((continuous_const.mul (r.pow 3)).mul ((continuous_const.add
        (continuous_const.mul r)).pow 3)) (fun x => by
          have := size_pos e (f x) (g x)
          dsimp;positivity)
  have y := (b.sub t).div (a.pow 2) fun x => pow_ne_zero _ (size_pos e _ _).ne'
  exact (t.mul v).add ((y.mul p).mul ((p.mul v).add (q.mul z)))
end Cap

end

/-! ## Cost of the flux at identical and opposite endpoints -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open PhaseLimit Planar Average
variable {δ θ β ρ u₀ v₀ B : ℝ} {f g F₀ F₁ F₂ P₁ P₂ : ℝ → ℝ}

namespace Cap

variable {w : ℝ} {V Z L R₁ : ℝ → ℝ}

variable {w₁ w₂ : Axis K ε m}

def reserve (w₁ : Axis K ε m) (x) := w₁.g x*(1+w₁.f x^2)
def limitU (K : ℝ) := (K+1)*K*K^2
def spend (w₁ : Axis K ε m) (β : ℝ) := β+β*w₁.cost

theorem reserve_ct (u : Axis K ε m) : Continuous (reserve u) :=
  u.cg.mul (continuous_const.add (u.df.continuous.pow 2))

theorem reserve_bound (u : Axis K ε m) : total (reserve u)≤K*(1+u.cost) := by
  unfold reserve
  simp only [mul_add,mul_one]
  rw [total_add u.cg u.continuous_cost]
  change total u.g+u.cost≤_
  nlinarith only [u.length,u.large,u.cost_nonneg]

theorem sizeU (u : Axis K ε m) (x) : |u.U₁ x|≤K^2*(1+u.f x^2) := by
  have i := u.nonneg
  have s : |u.f x|≤1+u.f x^2 := by
    linarith only [sq_nonneg (|u.f x|-1),sq_abs (u.f x),sq_nonneg (u.f x)]
  rw [Axis.U₁,abs_div,abs_mul,abs_mul,abs_of_pos u.mass,div_eq_mul_one_div]
  calc
    _ ≤ K*1*(1+u.f x^2)*K := by
      have := u.mass
      gcongr <;> first | exact u.boundU _ | exact u.boundT _ | exact u.lower
    _ = _ := by ring

theorem weightedU (u : Axis K ε m) (x) :
    u.g x*|u.U₁ x|≤K^2*reserve u x := by
  rw [reserve,mul_left_comm (K^2)]
  exact mul_le_mul_of_nonneg_left (sizeU u x) (u.pg' x).le

theorem freeU (u : Axis K ε m) (x) :
    |u.U₁ x|≤limitU K*reserve u x := by
  have v : 1≤(K+1)*K*u.g x := by
    have j : bend u.u x+ε^2≤K+1 :=
      add_le_add (u.boundE x) (pow_le_one₀ u.scale.le u.small)
    have r := mul_le_mul_of_nonneg_left j (u.pg' x).le
    rw [u.density] at r
    have s := (div_le_iff₀ u.mass).mp u.lower
    linarith only [s,mul_le_mul_of_nonneg_left r u.nonneg]
  unfold limitU
  rw [mul_assoc ((K+1)*K)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (weightedU u x) (by have := u.nonneg;positivity))
  rw [←mul_assoc]
  exact le_mul_of_one_le_left (abs_nonneg _) v
end Cap

end

/-! ## Integrating the opposite endpoints over a period -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open PhaseLimit Planar Average
variable {δ θ β ρ u₀ v₀ B : ℝ} {f g F₀ F₁ F₂ P₁ P₂ : ℝ → ℝ}

namespace Cap

variable {w : ℝ} {V Z L R₁ : ℝ → ℝ}

variable {w₁ w₂ : Axis K ε m}

def bridge (f g : ℝ → ℝ) (h x : ℝ) :=
  (f (x+h)+f x)*(g (x+h)+g x)

theorem bridge_ct (p : Continuous f) (q : Continuous g) :
    Continuous (Function.uncurry (bridge f g)) := by
  unfold Function.uncurry bridge
  fun_prop

theorem bridge_total (p : Continuous f) (q : Continuous g)
    (i : Periodic f) (j : Periodic g) :
    (∫ h in (0:ℝ)..1,total (bridge f g h))=
      2*total (fun x => f x*g x)+2*total f*total g := by
  rw [show (∫ h in (0:ℝ)..1,total (bridge f g h))=
      ∫ x in (0:ℝ)..1,∫ h in (0:ℝ)..1,bridge f g h x from
        rect_swap zero_le_one zero_le_one (bridge_ct p q).continuousOn]
  have sm (z : ℝ) (u : ℝ → ℝ) : total ((fun _ => z)*u)=z*total u := total_scale z u
  have a (x) : total (fun h => bridge f g h x)=
      total (fun y => f y*g y)+g x*total f+(f x*total g+f x*g x) := by
    let F y := (f y+f x)*(g y+g x)
    have e : Periodic F := fun y => by simp only [F,i y,j y]
    have y : (fun h => bridge f g h x)=fun h => F (h+x) := by
      funext h;rw [bridge,add_comm x h]
    rw [y,total_shift e]
    rw [show F=fun z => (f z*g z+g x*f z)+(f x*g z+f x*g x) by funext z;unfold F;ring]
    erw [total_add ((p.mul q).add (continuous_const.mul p))
      ((continuous_const.mul q).add continuous_const),total_add (p.mul q) (continuous_const.mul p),
      total_add (continuous_const.mul q) continuous_const]
    simp only [sm,total_const]
    rfl
  change total (fun x => total (fun h => bridge f g h x))=_
  simp only [a,mul_comm (g _ ) (total f),mul_comm (f _) (total g)]
  erw [total_add (continuous_const.add (continuous_const.mul q))
    ((continuous_const.mul p).add (p.mul q)),total_add continuous_const (continuous_const.mul q),
    total_add (continuous_const.mul p) (p.mul q)]
  simp only [sm,total_const]
  change total (fun y => f y*g y)+total f*total g+(total g*total f+total (fun y => f y*g y))=_
  ring
end Cap

end

/-! ## The overlap of the flux and the arclength density -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open PhaseLimit Planar Average
variable {δ θ β ρ u₀ v₀ B : ℝ} {f g F₀ F₁ F₂ P₁ P₂ : ℝ → ℝ}

namespace Cap

variable {w : ℝ} {V Z L R₁ : ℝ → ℝ}

variable {w₁ w₂ : Axis K ε m}

def bothCost (K : ℝ) := (2*K^2+2*K*limitU K)*K
def overlap (w₁ : Axis K ε m) (h) := total (bridge w₁.g (fun x => |w₁.U₁ x|) h)

theorem overlap_ct (w₁ : Axis K ε m) : Continuous (overlap w₁) :=
  continuousOn_univ.mp (ctotal (bridge_ct w₁.cg (loopU w₁).ct.abs).continuousOn)
theorem overlap_nn (w₁ : Axis K ε m) (h) : 0≤overlap w₁ h :=
  intervalIntegral.integral_nonneg zero_le_one fun x _ =>
    mul_nonneg (add_pos (w₁.pg' _) (w₁.pg' _)).le (by positivity)

theorem overlap_bound (u : Axis K ε m) :
    total (overlap u)≤bothCost K*(1+u.cost) := by
  have i := u.nonneg
  have c := (loopU u).ct.abs
  have p : Periodic (fun x => |u.U₁ x|) := fun x => by simp only [(loopU u).per x]
  change (∫ h in (0:ℝ)..1,total (bridge u.g (fun x => |u.U₁ x|) h))≤_
  rw [bridge_total u.cg c u.pg p]
  have y := total_mon (f:=fun x => u.g x*|u.U₁ x|) (g:=fun x => K^2*reserve u x)
    (u.cg.mul c) (continuous_const.mul (reserve_ct u)) (weightedU u)
  have t := total_mon (f:=fun x => |u.U₁ x|) (g:=fun x => limitU K*reserve u x)
    c (continuous_const.mul (reserve_ct u)) (freeU u)
  rw [total_scale] at t y
  have z : 0≤total (fun x => |u.U₁ x|) :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => abs_nonneg _
  have b : 0≤limitU K := by unfold limitU;positivity
  unfold bothCost
  rw [mul_assoc _ K]
  apply le_trans _ (mul_le_mul_of_nonneg_left (reserve_bound u) (by positivity))
  linarith only [y,mul_le_mul_of_nonneg_left t i,mul_le_mul_of_nonneg_right u.length z]
end Cap

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.force_space
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.drift_deriv
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.freeU
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.weightedU
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.bridge_total
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.overlap_bound
