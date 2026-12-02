import SolitonClassification.MeromorphicTraceField
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.CharP.Algebra

noncomputable section
open Complex Set Filter Polynomial
open scoped Topology BigOperators Polynomial
namespace ClosedSimilarity.AlgebraicContinuation

def traceConstant (u:Ultrafilter ℝ) : ℂ →+* Ultra u :=
  (Germ.coeRingHom (u:Filter ℝ)).comp (Pi.constRingHom ℝ ℂ)

instance (u:Ultrafilter ℝ) : CharZero (Ultra u) := charZero_of_injective_ringHom (traceConstant u).injective

def fiber (P:Rep[X]) (z:ℂ) : ℂ[X] := P.map (evalRep z)

def realValue (P:Rep[X]) (k:ℝ→ℂ) (t:ℝ) : ℂ := (fiber P t).eval (k t)

theorem trace_eval (u:Ultrafilter ℝ) (P:Rep[X]) (k:ℝ→ℂ) :
    Germ.ofFun (realValue P k) = P.eval₂ (trace u) (Germ.ofFun k) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    rw [Polynomial.eval₂_add,←hp,←hq]
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun t => by simp [realValue,fiber]
  | monomial n a =>
    rw [Polynomial.eval₂_monomial]
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun t => by simp [realValue,fiber,evalRep]

theorem germ_aeval (u:Ultrafilter ℝ) (P:Rep[X]) (k:ℝ→ℂ) :
    aeval (Germ.ofFun k : Ultra u) (P.map (coeff u))=Germ.ofFun (realValue P k) := by
  rw [trace_eval,aeval_def,Polynomial.eval₂_map]
  rfl

theorem generic_polynomial_eq (u:Ultrafilter ℝ) {s:ℝ} (lim:(u:Filter ℝ) ≤ 𝓝[≠] s)
    {P Q:Rep[X]} (h:P.map (coeff u)=Q.map (coeff u)) :
    ∀ᶠ z in codiscrete ℂ,fiber P z=fiber Q z := by
  classical
  let S:=P.support ∪ Q.support
  have ge (i:ℕ) : (P.coeff i).1=ᶠ[codiscrete ℂ] (Q.coeff i).1 :=
    germ_equal_generic u lim (by simpa only [coeff_map] using congrArg (fun p:Polynomial (coeffField u)=>p.coeff i) h)
  filter_upwards [(eventually_all_finset S).mpr (fun i _=>ge i)] with z hz
  ext i
  simp only [fiber,coeff_map]
  by_cases hi:i∈S
  · exact hz i hi
  · have noP:i∉P.support := fun h=>hi (Finset.mem_union_left _ h)
    have noQ:i∉Q.support := fun h=>hi (Finset.mem_union_right _ h)
    simp only [notMem_support_iff.mp noP,notMem_support_iff.mp noQ]

def monicForm {R:Type*} [CommRing R] {n:ℕ} (A:Fin n→R) : R[X] :=
  X^n+∑i,C (A i)*X^(i:ℕ)

theorem monicForm_coeff {K:Type*} [Field K] {P:K[X]} (h:P.Monic) :
    monicForm (fun i:Fin P.natDegree=>P.coeff i)=P := by
  conv_rhs => rw [P.as_sum_range_C_mul_X_pow,Finset.sum_range_succ]
  rw [←Fin.sum_univ_eq_sum_range,←leadingCoeff, h, C_1,one_mul,add_comm]
  rfl

theorem monicForm_map {R S:Type*} [CommRing R] [CommRing S] (f:R→+*S) {n:ℕ} (A:Fin n→R) :
    (monicForm A).map f=monicForm (fun i=>f (A i)) := by
  have sums : (∑i,C (A i)*X^(i:ℕ)).map f=∑i,(C (A i)*X^(i:ℕ)).map f :=
    map_sum (mapRingHom f) _ _
  simp [monicForm,sums]

theorem generic_nontrivial (u:Ultrafilter ℝ) {s:ℝ} (lim:(u:Filter ℝ) ≤ 𝓝[≠] s)
    {P:Rep[X]} {i:ℕ} {z:ℂ} (reg:AnalyticAt ℂ (P.coeff i).1 z) (nz:(P.coeff i).1 z≠0) :
    P.map (coeff u)≠0 := by
  intro h
  have ci : coeff u (P.coeff i)=coeff u 0 := by
    simpa only [coeff_map,coeff_zero,map_zero] using congrArg (fun q:Polynomial (coeffField u)=>q.coeff i) h
  have zero : (P.coeff i).1=ᶠ[𝓝[≠] z] fun _=>0 := germ_equal_punctured u lim (congrArg Subtype.val ci) z
  exact nz ((reg.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE continuousAt_const).mp zero).eq_of_nhds

end ClosedSimilarity.AlgebraicContinuation

