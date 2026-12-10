import LengthGrowth.ActualFlow.RadialTransversality
import LengthGrowth.ActualFlow.RadialPhaseInverse
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
namespace LengthGrowth.RadialWiener

private theorem periodic_test {P : ℝ} (hp : 0<P) {f : ℝ → Prop} (hf : Function.Periodic f P)
    (base : ∀u∈Icc 0 P,f u) (u : ℝ) : f u := by
  have inCell := toIcoMod_mem_Ico' hp u
  have cell := base (toIcoMod hp 0 u) ⟨inCell.1,inCell.2.le⟩
  rw [←self_sub_toIcoDiv_zsmul hp] at cell
  rwa [(hf.zsmul (toIcoDiv hp 0 u)).sub_eq] at cell

/-- The endpoint's nonvanishing radius and positive signed area density
persist jointly for every material label. Any two times in the resulting
window are close enough for the smooth principal-argument phase update. -/
theorem endpoint_window {P T : ℝ} (hp : 0<P) {J : Set ℝ} (jo : IsOpen J) (tj : T∈J) {X V : ℝ → ℝ → ℂ}
    (cx : ∀u,ContinuousAt (Function.uncurry X) (T,u))
    (cv : ∀u,ContinuousAt (Function.uncurry V) (T,u))
    (xp : ∀t∈J,Function.Periodic (X t) P) (vp : ∀t∈J,Function.Periodic (V t) P)
    (good : ∀u,0<‖X T u‖ ∧ 0<radialCross (X T u) (V T u)) :
    ∃U:Set ℝ, IsOpen U ∧ T∈U ∧ ∀t∈U,∀s∈U,∀u,‖X t u-X s u‖<‖X s u‖ ∧
      0<radialCross (X t u) (V t u) := by
  let test := fun (p:ℝ×ℝ) (u:ℝ)=> ‖X p.1 u-X p.2 u‖<‖X p.2 u‖ ∧
    0<radialCross (X p.1 u) (V p.1 u)
  have localTest (u : ℝ) : ∀ᶠ z:(ℝ×ℝ)×ℝ in 𝓝 ((T,T),u),test z.1 z.2 := by
    have left : ContinuousAt (fun z:(ℝ×ℝ)×ℝ=>X z.1.1 z.2) ((T,T),u) :=
      (cx u).comp (x:=((T,T),u)) (g:=Function.uncurry X) (f:=fun z:(ℝ×ℝ)×ℝ=>(z.1.1,z.2)) (continuousAt_fst.fst.prodMk continuousAt_snd)
    have right : ContinuousAt (fun z:(ℝ×ℝ)×ℝ=>X z.1.2 z.2) ((T,T),u) :=
      (cx u).comp (x:=((T,T),u)) (g:=Function.uncurry X) (f:=fun z:(ℝ×ℝ)×ℝ=>(z.1.2,z.2)) (continuousAt_fst.snd.prodMk continuousAt_snd)
    have vel : ContinuousAt (fun z:(ℝ×ℝ)×ℝ=>V z.1.1 z.2) ((T,T),u) :=
      (cv u).comp (x:=((T,T),u)) (g:=Function.uncurry V) (f:=fun z:(ℝ×ℝ)×ℝ=>(z.1.1,z.2)) (continuousAt_fst.fst.prodMk continuousAt_snd)
    have det : ContinuousAt (fun z:(ℝ×ℝ)×ℝ=>radialCross (X z.1.1 z.2) (V z.1.1 z.2)) ((T,T),u) := by
      unfold radialCross;fun_prop
    exact ((left.sub right).norm.eventually_lt right.norm (by simpa using (good u).1)).and
      (continuousAt_const.eventually_lt det ((good u).2))
  have compactWindow := (isCompact_Icc (a:=(0:ℝ)) (b:=P)).eventually_forall_of_forall_eventually
    (x₀:=(T,T)) (P:=test) (fun u _=>localTest u)
  obtain ⟨A,B,ao,atop,bo,btop,win⟩ := mem_nhds_prod_iff'.mp compactWindow
  refine ⟨(A∩B)∩J,(ao.inter bo).inter jo,⟨⟨atop,btop⟩,tj⟩,?_⟩
  intro t ht s hs u
  apply periodic_test hp (f:=test (t,s)) _ (win (show (t,s)∈A ×ˢ B from ⟨ht.1.1,hs.1.2⟩)) u
  intro v
  simp only [test,xp t ht.2 v,xp s hs.2 v,vp t ht.2 v]

/-- For a positive-radius polar lift, the sign of its angle derivative is
the sign of the material determinant, independently of the radial derivative. -/
theorem phase_derivative_sign {X : ℝ → ℂ} {θ : ℝ → ℝ} {u : ℝ}
    (pos : X u≠0) (dx : DifferentiableAt ℝ X u) (dθ : DifferentiableAt ℝ θ u)
    (representation : ∀v,X v=(‖X v‖:ℂ)*axis (θ v))
    (det : 0<radialCross (X u) (deriv X u)) : 0<deriv θ u := by
  let A := axis (θ u)
  let p := deriv (fun v=>‖X v‖) u
  let b := deriv θ u
  let r := ‖X u‖
  have da : HasDerivAt axis (A*Complex.I) (θ u) := by
    change HasDerivAt (fun x:ℝ=>Complex.exp ((x:ℂ)*Complex.I)) (Complex.exp ((θ u:ℂ)*Complex.I)*Complex.I) (θ u)
    simpa only [id_eq,one_mul,Complex.ofReal_one] using
      (((hasDerivAt_id (θ u)).ofReal_comp.mul_const Complex.I).cexp)
  have lift := (dx.norm ℝ pos).hasDerivAt.ofReal_comp.mul (da.scomp u dθ.hasDerivAt)
  have d : deriv X u=(p:ℂ)*A+(r:ℂ)*((b:ℂ)*(A*Complex.I)) := by
    calc
      deriv X u = deriv ((fun v=>(‖X v‖:ℂ)) * (axis ∘ θ)) u := congrArg (fun f:ℝ→ℂ=>deriv f u) (funext representation)
      _ = _ := by simpa only [Function.comp_apply,Complex.real_smul,p,r,b,A] using lift.deriv
  have unit : conj A*A=1 := by rw [Complex.conj_mul',axis_norm];norm_num
  change 0<(conj (X u)*deriv X u).im at det
  rw [d,representation u] at det
  have eq : conj ((r:ℂ)*A)*((p:ℂ)*A+(r:ℂ)*((b:ℂ)*(A*Complex.I))) =
      ((r*p:ℝ):ℂ)+((r^2*b:ℝ):ℂ)*Complex.I := by
    rw [map_mul,Complex.conj_ofReal]
    push_cast
    linear_combination ((r:ℂ)*(p:ℂ)+(r:ℂ)^2*(b:ℂ)*Complex.I)*unit
  change 0<(conj ((r:ℂ)*A)*((p:ℂ)*A+(r:ℂ)*((b:ℂ)*(A*Complex.I)))).im at det
  rw [eq] at det
  simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
    Complex.I_re,Complex.I_im,mul_one,zero_mul,add_zero,zero_add] at det
  exact (mul_pos_iff_of_pos_left (sq_pos_of_pos (norm_pos_iff.mpr pos))).mp det

end LengthGrowth.RadialWiener
#print axioms LengthGrowth.RadialWiener.endpoint_window
#print axioms LengthGrowth.RadialWiener.phase_derivative_sign
