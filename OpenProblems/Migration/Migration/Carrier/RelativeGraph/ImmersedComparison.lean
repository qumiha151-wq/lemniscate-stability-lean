import Migration.Carrier.RelativeGraph.FrozenGraph

/-! # Relative height estimates for an immersed ordinary free flow -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace RelativeGraph

section
open Stress
variable {M : Stress.Motion} {S t s q x y a b m : ℝ} {V : ℝ → ℝ → ℝ}

def absc (M : Stress.Motion) (t s : ℝ) := (M.γ t s).re
def ord (M : Stress.Motion) (t s : ℝ) := (M.γ t s).im
def cosT (M : Stress.Motion) (t s : ℝ) := (M.T t s).re
def sinT (M : Stress.Motion) (t s : ℝ) := (M.T t s).im
def trace (M : Stress.Motion) (V : ℝ → ℝ → ℝ) (t s : ℝ) := V t (absc M t s)
def proj (M : Stress.Motion) (V : ℝ → ℝ → ℝ) (j : ℕ) := trace M (spatial V j)

/-- The cutoff and its derivatives in arclength and in the normal direction.
The square root a and the margin e need not have derivatives. -/
structure Cut where
  a : ℝ → ℝ → ℝ
  e : ℝ → ℝ → ℝ
  i : ℝ → ℝ → ℝ
  j : ℝ → ℝ → ℝ
  N : ℝ → ℝ → ℝ

def Cut.W (J : Cut) (t s : ℝ) := J.a t s^2

structure Cut.Moves (J : Cut) (M : Stress.Motion) (S : ℝ) : Prop where
  ca : Joint J.a
  ce : Joint J.e
  ci : Joint J.i
  cn : Joint J.N
  period : ∀ t∈Icc 0 S, Function.Periodic (J.W t) (M.L t)
  ds : ∀ t∈Icc 0 S, ∀ s, HasDerivAt (J.W t) (J.i t s) s
  di : ∀ t∈Icc 0 S, ∀ s, HasDerivAt (J.i t) (J.j t s) s
  dt : ∀ t∈Ioo 0 S, ∀ q, HasDerivAt (fun u => J.W u (q*M.L u))
    (let s := q*M.L t
     M.v t s*J.i t s - M.F t s*J.N t s) t

def relative (M : Stress.Motion) (V : ℝ → ℝ → ℝ) (J : Cut) (t : ℝ) : SectionData :=
  let c := cosT M t
  let d := sinT M t
  let k := M.K t
  let p := proj M V 1 t
  let q := proj M V 2 t
  let r := proj M V 3 t
  let z := proj M V 4 t
  { a := J.a t
    e := J.e t
    i := J.i t
    j := J.j t
    N := J.N t
    r := fun s => ord M t s - trace M V t s
    f := fun s => tilt (c s) (d s) (p s)
    g := fun s => bend (c s) (d s) (k s) (p s) (q s)
    h := fun s => third (c s) (d s) (k s) (M.Ks t s) (p s) (q s) (r s)
    A := fun s => flux (c s) (d s) (k s) (p s) (q s)
    B := fun s => source (c s) (d s) (k s) (p s) (q s) (r s) (z s)
    U := fun s => -weight (c s) (d s) (p s)*M.F t s - trace M (speed V) t s
    Us := fun s => (k s*tilt (c s) (d s) (p s) - q s*c s*d s)*M.F t s +
      weight (c s) (d s) (p s)*(M.spin t s-M.v t s*k s) - c s*trace M (speedX V) t s
    k := k
    F := M.F t }

structure Compare (M : Stress.Motion) (S : ℝ) (V : ℝ → ℝ → ℝ) : Prop where
  flow : Stress.Flow M S
  graph : Trial V

end

/-! ## Arclength differentiation of the horizontal traces -/

section
open Stress
variable {M : Stress.Motion} {S t s q x y a b m : ℝ} {V : ℝ → ℝ → ℝ}
variable {J : Cut}
namespace Compare
variable (h : Compare M S V)
include h

theorem circle (ht : t∈Icc 0 S) (s : ℝ) : cosT M t s^2+sinT M t s^2=1 := by
  have p := Complex.sq_norm (M.T t s)
  rw [h.flow.T_unit ht] at p
  simpa [cosT,sinT,Complex.normSq_apply,pow_two] using p.symm

theorem horizontal (ht : t∈Icc 0 S) (s : ℝ) :
    HasDerivAt (absc M t) (cosT M t s) s := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (h.flow.dx t ht s))

theorem vertical (ht : t∈Icc 0 S) (s : ℝ) :
    HasDerivAt (ord M t) (sinT M t s) s := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (h.flow.dx t ht s))

theorem arc (ht : t∈Icc 0 S) (s : ℝ) :
    Along (cosT M t) (sinT M t) (M.K t) (M.Ks t) (proj M V 1 t) (proj M V 2 t) (proj M V 3 t)
      ((M.p t).ddk s) (proj M V 4 t s) s := by
  refine ⟨?_,?_,(M.p t).d0 s,(M.p t).d1 s,
    (h.graph.dx 1 t _).comp s (h.horizontal ht s),
    (h.graph.dx 2 t _).comp s (h.horizontal ht s),
    (h.graph.dx 3 t _).comp s (h.horizontal ht s)⟩
  · apply (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (M.T_s t s)).congr_deriv
    simp [sinT,Motion.N]
  apply (Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (M.T_s t s)).congr_deriv
  simp [cosT,Motion.N]

theorem height_s (J : Cut) (ht : t∈Icc 0 S) (s : ℝ) :
    HasDerivAt (relative M V J t).r ((relative M V J t).f s) s :=
  (h.vertical ht s).sub ((h.graph.slope t _).comp s (h.horizontal ht s))

end Compare

end

/-! ## Both spatial flux equations for the actual comparison fields -/

section
open Stress
variable {M : Stress.Motion} {S t s q x y a b m : ℝ} {V : ℝ → ℝ → ℝ}
variable {J : Cut}
namespace Compare
variable (h : Compare M S V)
include h

theorem speed_s (ht : t∈Ioo 0 S) (J : Cut) (s : ℝ) :
    HasDerivAt (relative M V J t).U ((relative M V J t).Us s) s := by
  have k := Ioo_subset_Icc_self ht
  have p := (h.graph.speed_derivative.2 t _).comp s (h.horizontal k s)
  apply ((((h.arc k s).normal.neg).mul (h.flow.df t k s)).sub p).congr_deriv
  simp only [relative,Pi.neg_apply,(h.flow.first_law ht s).2,trace]
  ring

theorem flux_s (ht : t∈Icc 0 S) (J : Cut) (s : ℝ) :
    HasDerivAt (relative M V J t).V ((relative M V J t).B s-(relative M V J t).U s) s := by
  have a := (h.arc ht s).divergence
  simp only [split] at a
  apply a.congr_deriv
  simp only [relative,Motion.F,Jet.F,Motion.K,trace,speed,proj]
  ring

end Compare

end

/-! ## The geometric traces of the two periodic fluxes -/

section
open Stress
variable {M : Stress.Motion} {S t s q x y a b m : ℝ} {V : ℝ → ℝ → ℝ}
variable {J : Cut}
namespace Compare
variable (h : Compare M S V)
include h

theorem mass_period (w : J.Moves M S) (t : ℝ) (ht : t∈Icc 0 S) :
    (relative M V J t).measureE (M.L t) = (relative M V J t).measureE 0 := by
  have p : J.a t (M.L t)^2=J.a t 0^2 := by simpa [Cut.W] using w.period t ht 0
  have z : M.γ t (M.L t)=M.γ t 0 := by simpa using h.flow.closed t ht 0
  have k : M.T t (M.L t)=M.T t 0 := by simpa using h.flow.pT ht 0
  simp only [SectionData.measureE,density,relative,p,proj,trace,cosT,sinT,ord,absc,z,k]

theorem flux_period (w : J.Moves M S) (ht : t∈Icc 0 S) (m : ℝ) :
    (relative M V J t).spatialFlux m (M.L t) = (relative M V J t).spatialFlux m 0 := by
  have p : J.a t (M.L t)^2=J.a t 0^2 := by simpa [Cut.W] using w.period t ht 0
  have j : J.i t (M.L t)=J.i t 0 := by
    simpa using periodic_derivative (w.period t ht) (w.ds t ht) 0
  have z : M.γ t (M.L t)=M.γ t 0 := by simpa using h.flow.closed t ht 0
  have k : M.T t (M.L t)=M.T t 0 := by simpa using h.flow.pT ht 0
  have i : M.F t (M.L t)=M.F t 0 := by simpa [Motion.F] using (h.flow.loop ht).F 0
  simp only [SectionData.spatialFlux,SectionData.W,SectionData.V,relative,p,proj,trace,
    cosT,sinT,ord,absc,z,k,j,i,Motion.K,Motion.Ks,(h.flow.loop ht).k0,(h.flow.loop ht).dk0]

end Compare

end

/-! ## Joint continuity without an extra regularity assumption on curvature derivatives -/

section
open Stress
variable {M : Stress.Motion} {S t s q x y a b m : ℝ} {V : ℝ → ℝ → ℝ}
variable {J : Cut}
namespace Compare
variable (h : Compare M S V)
include h

theorem ctrace {H : ℝ → ℝ → ℝ} (p : Joint H) : Joint (trace M H) :=
  p.comp (continuous_fst.prodMk (Complex.continuous_re.comp h.flow.cx))

theorem cjet (j : ℕ) : Joint (proj M V j) := h.ctrace (h.graph.joint j)

theorem ccos : Joint (cosT M) := Complex.continuous_re.comp h.flow.cT
theorem csin : Joint (sinT M) := Complex.continuous_im.comp h.flow.cT

theorem cr (J : Cut) : Joint (fun t => (relative M V J t).r) :=
  (Complex.continuous_im.comp h.flow.cx).sub (h.ctrace h.graph.height)
theorem cf (J : Cut) : Joint (fun t => (relative M V J t).f) :=
  h.csin.sub ((h.cjet 1).mul h.ccos)
theorem cw : Joint (fun t s => weight (cosT M t s) (sinT M t s) (proj M V 1 t s)) :=
  h.ccos.add ((h.cjet 1).mul h.csin)
theorem cg (J : Cut) : Joint (fun t => (relative M V J t).g) :=
  (h.cw.mul h.flow.ck).sub ((h.cjet 2).mul (h.ccos.pow 2))

theorem cU (J : Cut) : Joint (fun t => (relative M V J t).U) :=
  (h.cw.neg.mul h.flow.cF).sub (h.ctrace h.graph.velocity)

/-- Replace the spatial derivative of normal force by spin. The resulting
field extends continuously to both endpoint times. -/
theorem cUs (J : Cut) : Joint (fun t => (relative M V J t).Us) :=
  ((((h.flow.ck.mul (h.cf J)).sub (((h.cjet 2).mul h.ccos).mul h.csin)).mul h.flow.cF).add
    (h.cw.mul (h.flow.cspin.sub (h.flow.cv.mul h.flow.ck)))).sub
    (h.ccos.mul (h.ctrace h.graph.speed_derivative.1))

theorem regular (w : J.Moves M S) (t : ℝ) (ht : t∈Ioo 0 S) :
    (relative M V J t).Regular := by
  have k := Ioo_subset_Icc_self ht
  exact ⟨w.ds t k,w.di t k,h.height_s J k,
    fun s => (h.arc k s).slope,fun s => (h.arc k s).curvature,h.speed_s ht J,h.flux_s k J,
    w.ca.comp (continuous_const.prodMk continuous_id),w.ce.comp (continuous_const.prodMk continuous_id),
    w.cn.comp (continuous_const.prodMk continuous_id),(M.p t).ck,(M.p t).cF,
    (h.cUs J).comp (continuous_const.prodMk continuous_id)⟩

end Compare

end

/-! ## The material derivatives of the actual height and its slope -/

section
open Stress
variable {M : Stress.Motion} {S t s q x y a b m : ℝ} {V : ℝ → ℝ → ℝ}
variable {J : Cut}
namespace Compare
variable (h : Compare M S V)
include h

theorem absc_t (ht : t∈Ioo 0 S) (q : ℝ) :
    HasDerivAt (fun u => absc M u (q*M.L u))
      (let s := q*M.L t
       M.F t s*sinT M t s+M.v t s*cosT M t s) t := by
  apply (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (h.flow.free t ht q)).congr_deriv
  simp [mat,Motion.vel,Motion.N,sinT,cosT,add_comm]

theorem ord_t (ht : t∈Ioo 0 S) (q : ℝ) :
    HasDerivAt (fun u => ord M u (q*M.L u))
      (let s := q*M.L t; -M.F t s*cosT M t s+M.v t s*sinT M t s) t := by
  apply (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (h.flow.free t ht q)).congr_deriv
  simp [mat,Motion.vel,Motion.N,sinT,cosT]
  ring

theorem height_t (J : Cut) (t : ℝ) (ht : t∈Ioo 0 S) (q : ℝ) :
    HasDerivAt (fun u => (relative M V J u).r (q*M.L u))
      (let s := q*M.L t
       (relative M V J t).U s + M.v t s*(relative M V J t).f s) t := by
  apply ((h.ord_t ht q).sub (h.graph.path ht.1 (h.absc_t ht q))).congr_deriv
  simp only [relative,weight,tilt,proj,trace]
  ring

theorem slope_t (J : Cut) (t : ℝ) (ht : t∈Ioo 0 S) (q : ℝ) :
    HasDerivAt (fun u => (relative M V J u).f (q*M.L u))
      (let s := q*M.L t
       (relative M V J t).Us s + M.v t s*(relative M V J t).g s -
         M.K t s*M.F t s*(relative M V J t).f s) t := by
  have a := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (h.flow.dT t ht q)
  have b := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (h.flow.dT t ht q)
  apply (b.sub ((h.graph.tangent_path ht.1 (h.absc_t ht q)).mul a)).congr_deriv
  simp [relative,bend,weight,tilt,proj,trace,sinT,cosT,mat,Motion.turn,Motion.N]
  ring

end Compare

end

/-! ## The moving energy law for every ordinary motion with a transported cutoff -/

section
open Stress
variable {M : Stress.Motion} {S t s q x y a b m : ℝ} {V : ℝ → ℝ → ℝ}
variable {J : Cut}
namespace Compare
variable (h : Compare M S V)
include h

/-- No graphical parametrization of the closed curve appears in this
comparison theorem. The graph is evaluated at each horizontal coordinate,
with no count or orientation assigned to its preimages. -/
theorem moving (w : J.Moves M S) : Moving M S (relative M V J) where
  flow := h.flow
  curvature _ := rfl
  force _ := rfl
  space := h.regular w
  period t ht := h.mass_period w t (Ioo_subset_Icc_self ht)
  cr := h.cr J
  cf := h.cf J
  cg := h.cg J
  cU := h.cU J
  cUs := h.cUs J
  cw := w.ca.pow 2
  ci := w.ci
  cn := w.cn
  dw := w.dt
  dr := h.height_t J
  df := h.slope_t J

theorem observe (w : J.Moves M S) (l : 1≤M.L S) (p : s∈Icc 0 (M.L S))
    (a : J.a S s=1) (k : ∀ y∈Icc 0 (M.L S), |J.i S y| ≤ J.a S y*(J.a S y+J.e S y)) :
    (ord M S s - trace M V S s)^2 ≤ 8*energy M (relative M V J) S +
      ∫ y in (0:ℝ)..M.L S, J.e S y^2*(ord M S y - trace M V S y)^2 := by
  have t : S∈Icc 0 S := ⟨h.flow.dur.le,le_rfl⟩
  exact (h.moving w).center l p a (w.ds S t) (h.height_s J t)
    (w.ce.comp (continuous_const.prodMk continuous_id)) k

end Compare

end

/-! ## A shallow reference and local bounds for the actual curvature -/

section
open Stress
variable {M : Stress.Motion} {S t s q x y a b m : ℝ} {V : ℝ → ℝ → ℝ}
variable {J : Cut}

def Shallow (V : ℝ → ℝ → ℝ) (b : ℝ) :=
  ∀ t, 0≤t → ∀ x, ∀ j∈Icc (1:ℕ) 4, |spatial V j t x|≤b^2

namespace Compare
variable (h : Compare M S V)
include h

theorem scale (ht : t∈Icc 0 S) (p : b∈Icc (0:ℝ) 1) (u : Shallow V b)
    (z : b≤m) (k : |M.K t s|≤m) :
    Scale (cosT M t s) (sinT M t s) (M.K t s) (proj M V 1 t s) (proj M V 2 t s)
      (proj M V 3 t s) (proj M V 4 t s) m := by
  have r := u t ht.1 (absc M t s)
  have i : b^2≤1 := by simpa using pow_le_pow_left₀ p.1 p.2 2
  have j := pow_le_pow_left₀ p.1 z 2
  exact ⟨h.circle ht s,k,(r 1 (by decide)).trans i,(r 2 (by decide)).trans i,
    (r 3 (by decide)).trans i,(r 2 (by decide)).trans j,(r 3 (by decide)).trans j,r 4 (by decide) |>.trans j⟩

theorem jets (J : Cut) (ht : t∈Icc 0 S) (p : b∈Icc (0:ℝ) 1) (u : Shallow V b) (s : ℝ) :
    (relative M V J t).f s ^ 2 ≤ 4 ∧
      (relative M V J t).g s ^ 2 ≤ 8*M.K t s ^ 2+2 := by
  have r := h.scale ht p u (le_max_left _ _) (le_max_right _ (|M.K t s|))
  constructor
  · simpa only [relative,sq_abs,show (2:ℝ)^2=4 by norm_num] using pow_le_pow_left₀ (abs_nonneg _) r.fm 2
  have e : |(relative M V J t).g s| ≤ 2*|M.K t s|+1 := by
    unfold relative bend
    dsimp only
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_pow]
    have f := mul_le_mul_of_nonneg_right r.bm (abs_nonneg (M.K t s))
    apply add_le_add f
    exact (mul_le_one₀ r.bend (by positivity) (pow_le_one₀ (abs_nonneg _) r.cm))
  have v := pow_le_pow_left₀ (abs_nonneg _) e 2
  rw [sq_abs] at v
  apply v.trans
  rw [←sq_abs (M.K t s)]
  nlinarith [sq_nonneg (2*|M.K t s|-1)]

end Compare

end

/-! ## A pointwise criterion using only cutoff derivatives and curvature -/

section
open Stress
variable {M : Stress.Motion} {S t s q x y a b m : ℝ} {V : ℝ → ℝ → ℝ}
variable {J : Cut}

def Cut.Off (J : Cut) (t s : ℝ) :=
  J.a t s=0 ∧ J.i t s=0 ∧ J.j t s=0 ∧ J.N t s=0 ∧ J.e t s=0

structure Cut.Active (J : Cut) (M : Stress.Motion) (t s b m : ℝ) (v : ℝ → ℝ) : Prop where
  root : 0 ≤ J.a t s
  error : 0 ≤ J.e t s
  first : |J.i t s| ≤ b*J.a t s*(J.a t s+J.e t s)
  normal : |J.N t s| ≤ b*J.a t s*(J.a t s+J.e t s)
  second : |J.j t s| ≤ 128*m*J.a t s*(J.a t s+J.e t s)
  k : |M.K t s| ≤ m
  rate : |M.F t s| * (|M.K t s|+b) ≤ v s

namespace Compare
variable (h : Compare M S V)
include h

theorem growth {v : ℝ → ℝ} {L : ℝ} (w : J.Moves M S)
    (ht : t∈Ioo 0 S) (p : b∈Icc (0:ℝ) 1) (u : Shallow V b) (z : b≤m)
    (l : M.L t < 1 → ∀ s∈Icc 0 (M.L t), J.Off t s)
    (c : Continuous v) (n : ∀ s∈Icc 0 (M.L t), 0≤v s) (d : (∫ s in (0:ℝ)..M.L t, v s) ≤ L)
    (r : ∀ s∈Icc 0 (M.L t), J.Off t s ∨ J.Active M t s b m v) :
    deriv (energy M (relative M V J)) t ≤ 2*cost (128*m) L * energy M (relative M V J) t +
      ∫ s in (0:ℝ)..M.L t, (relative M V J t).remainder (128*m) L b s := by
  refine (h.moving w).balance ht ?_ p.1 c n d (h.flux_period w (Ioo_subset_Icc_self ht) _) ?_
  · exact fun a s k => ⟨(l a s k).1,(l a s k).2.2.2.1⟩
  intro s k
  rcases r s k with f|f
  · exact Or.inl f
  refine Or.inr ⟨from_arc (h.scale (Ioo_subset_Icc_self ht) p u z f.k) f.root f.error
    ?_ ?_ f.second,f.normal,f.rate⟩
  · have e : b≤128*m := by linarith only [p.1,z]
    exact f.first.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e f.root)
      (add_nonneg f.root f.error))
  exact f.first.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left f.root p.2)
    (add_nonneg f.root f.error))

end Compare

end

end RelativeGraph

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.RelativeGraph.Compare.arc
#print axioms MigrationGeometry.Carrier.RelativeGraph.Compare.circle
#print axioms MigrationGeometry.Carrier.RelativeGraph.Compare.speed_s
#print axioms MigrationGeometry.Carrier.RelativeGraph.Compare.flux_s
#print axioms MigrationGeometry.Carrier.RelativeGraph.Compare.flux_period
#print axioms MigrationGeometry.Carrier.RelativeGraph.Compare.regular
#print axioms MigrationGeometry.Carrier.RelativeGraph.Compare.height_t
#print axioms MigrationGeometry.Carrier.RelativeGraph.Compare.slope_t
#print axioms MigrationGeometry.Carrier.RelativeGraph.Compare.moving
#print axioms MigrationGeometry.Carrier.RelativeGraph.Compare.observe
#print axioms MigrationGeometry.Carrier.RelativeGraph.Compare.scale
#print axioms MigrationGeometry.Carrier.RelativeGraph.Compare.jets
#print axioms MigrationGeometry.Carrier.RelativeGraph.Compare.growth
