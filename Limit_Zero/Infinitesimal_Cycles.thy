theory Infinitesimal_Cycles
  imports Two_Movers
begin

section \<open>First-order changes of a weighted cycle\<close>

definition commutator :: "complex ^ 'd::finite ^ 'd \<Rightarrow> complex ^ 'd ^ 'd \<Rightarrow> complex ^ 'd ^ 'd" where
  "commutator A B = A ** B - B ** A"

lemma matrix_diff_mult: "(A - B) ** C = A ** C - B ** C" "C ** (A - B) = C ** A - C ** B" for A B C :: "complex ^ 'd::finite ^ 'd"
  by (simp_all add: matrix_matrix_mult_def vec_eq_iff sum_subtractf algebra_simps)

lemma mscale_arith: "mscale c (A + B) = mscale c A + mscale c B" "mscale c (A - B) = mscale c A - mscale c B" "mscale c (mscale c' A) = mscale (c * c') A"
  "mscale (c + c') A = mscale c A + mscale c' A" "mscale (c - c') A = mscale c A - mscale c' A" "mscale 1 A = A" "mscale 0 A = 0"
  for A B :: "complex ^ 'd::finite ^ 'd"
  by (simp_all add: vec_eq_iff algebra_simps)

lemma commutator_vector: "commutator A B *v v = A *v (B *v v) - B *v (A *v v)"
  by (simp add: commutator_def matrix_vector_mult_diff_rdistrib matrix_vector_mul_assoc)

lemma commutator_scale: "commutator A (mscale c B) = mscale c (commutator A B)" "commutator (mscale c A) B = mscale c (commutator A B)"
  by (simp_all add: commutator_def mult_mscale mscale_arith)

lemma commutator_diff: "commutator (A - B) C = commutator A C - commutator B C" "commutator C (A - B) = commutator C A - commutator C B"
  by (simp_all add: commutator_def matrix_diff_mult)

lemma trace_commutator:
  assumes "commutator W A = 0" shows "trace (W ** commutator B A) = 0" "trace (W ** commutator A B) = 0"
proof -
  have WA: "W ** A = A ** W" using assms by (simp add: commutator_def)
  have t: "trace (W ** (B ** A)) = trace (W ** (A ** B))"
    unfolding matrix_mul_assoc WA using trace_cyclic[of "W ** B" A] by (simp only: matrix_mul_assoc)
  show "trace (W ** commutator B A) = 0" "trace (W ** commutator A B) = 0"
    unfolding commutator_def matrix_diff_mult trace_sub t by simp_all
qed

text \<open>Let $b_m=V^me_i$ be a weighted cycle with $e_q=b_1$ and $e_p\in\mathbb Cb_{d-1}$. The first-order changes of the three algebras
would then satisfy the identity below, which has no solution.\<close>

theorem infinitesimal_cycles_impossible:
  fixes V :: "complex ^ 'd::finite ^ 'd" and e :: "'d \<Rightarrow> complex ^ 'd" and i q p :: 'd
  defines "b \<equiv> \<lambda>m. matrix_power V m *v e i" and "VV \<equiv> V ** V"
  assumes d: "4 \<le> CARD('d)" and U: "adj V ** V = mat 1" and e: "\<And>i p. cinner (e i) (e p) = (if i = p then 1 else 0)"
    and orth: "\<And>j k. j < CARD('d) \<Longrightarrow> k < CARD('d) \<Longrightarrow> cinner (b j) (b k) = (if j = k then 1 else 0)"
    and ex: "\<And>r. \<exists>l < CARD('d). \<exists>\<beta>. e r = \<beta> *s b l" and q: "b 1 = e q" and p: "e p = \<beta> *s b (CARD('d) - 1)"
    and s: "\<sigma> \<noteq> 0" "\<sigma>' \<noteq> 0"
    and N: "N = mscale c (commutator (outer (e i) (e p)) (mscale \<sigma>' VV)) + mscale c' (commutator (mscale \<sigma> V) (outer (e q) (e p)))"
    and jacobi: "commutator N V = commutator (commutator (outer (e q) (e i)) (mscale \<sigma> V)) (mscale \<sigma>' VV)"
  shows False
proof -
  let ?E = "outer (e q) (e i)"
  define R where "R = N - mscale (\<sigma> * \<sigma>') (commutator ?E VV)"
  have bS: "V *v b m = b (Suc m)" for m by (simp add: b_def matrix_vector_mul_assoc)
  have VVv: "VV *v v = V *v (V *v v)" for v by (simp add: VV_def matrix_vector_mul_assoc)
  have b0: "b 0 = e i" by (simp add: b_def)
  have "commutator (commutator ?E V) VV = commutator (commutator ?E VV) V"
    unfolding commutator_def VV_def by (simp add: matrix_diff_mult matrix_mul_assoc)
  hence "commutator R V = 0" unfolding R_def commutator_diff jacobi commutator_scale by (simp add: mscale_arith mult.commute)
  hence RV: "R *v (V *v v) = V *v (R *v v)" for v using commutator_vector[of R V v] by simp
  have lt: "1 < CARD('d)" "2 < CARD('d)" "CARD('d) - 1 \<noteq> 0" "CARD('d) - 1 \<noteq> 1" "CARD('d) - 1 \<noteq> 2" "CARD('d) - 1 < CARD('d)" "0 < CARD('d)" using d by simp_all
  have ep: "cinner (e p) (b 0) = 0" "cinner (e p) (b 1) = 0" "cinner (e p) (b 2) = 0"
    unfolding p cinner_scale_left using orth lt by simp_all
  have ei: "cinner (e i) (b 2) = 0" "cinner (e i) (b 0) = 1" unfolding b0[symmetric] using orth[of 0 2] orth[of 0 0] lt by simp_all
  have b: "V *v e i = b 1" "V *v b 1 = b 2" "V *v b 2 = b 3" "V *v (V *v e i) = b 2" using bS[of 0] bS[of 1] bS[of 2] by (simp_all add: b0 numeral_2_eq_2 numeral_3_eq_3)
  have "N *v e i = 0"
    unfolding N matrix_vector_mult_add_rdistrib mscale_vector commutator_vector cinner_outer VVv b matrix_vector_scale cinner_scale_right ep ep[unfolded b0]
    by simp
  moreover have "commutator ?E VV *v e i = - b 3"
    unfolding commutator_vector cinner_outer VVv b ei ei[unfolded b0] using b q by simp
  ultimately have R0: "R *v b 0 = (\<sigma> * \<sigma>') *s b 3" unfolding R_def b0 matrix_vector_mult_diff_rdistrib mscale_vector by simp
  have Rb: "R *v b k = (\<sigma> * \<sigma>') *s b (3 + k)" for k
  proof (induction k)
    case (Suc k)
    have "R *v b (Suc k) = V *v (R *v b k)" unfolding bS[symmetric] RV ..
    thus ?case unfolding Suc matrix_vector_scale bS by simp
  qed (simp add: R0)
  let ?C = "V ** (V ** V)"
  have Cb: "?C *v b k = b (3 + k)" for k by (simp add: matrix_vector_mul_assoc[symmetric] bS numeral_3_eq_3)
  have Be: "basis_on UNIV e" unfolding basis_on_def using e vector_expansion[OF e] by simp
  have R: "R = mscale (\<sigma> * \<sigma>') ?C"
  proof (rule equal_on_basis[OF Be])
    fix r
    obtain l \<gamma> where "e r = \<gamma> *s b l" using ex by blast
    thus "R *v e r = mscale (\<sigma> * \<sigma>') ?C *v e r" by (simp only: matrix_vector_scale Rb mscale_vector Cb vec.scale_scale mult.commute)
  qed
  have U': "V ** adj V = mat 1" using U by (simp only: matrix_left_right_inverse)
  define W where "W = adj V ** (adj V ** adj V)"
  have WV: "W ** V = adj V ** adj V" "V ** W = adj V ** adj V"
    unfolding W_def matrix_mul_assoc[symmetric] U unfolding matrix_mul_assoc U' by simp_all
  have W1: "commutator W V = 0" unfolding commutator_def WV by simp
  have W2: "commutator W VV = 0" unfolding commutator_def VV_def matrix_mul_assoc WV(1) unfolding matrix_mul_assoc[symmetric] WV(2) WV(1)
    by (simp only: matrix_mul_assoc U') (simp only: matrix_mul_assoc[symmetric] U matrix_mul_lid matrix_mul_rid diff_self)
  have WC: "W ** ?C = mat 1"
  proof -
    have "W ** ?C = (W ** V) ** (V ** V)" by (simp only: matrix_mul_assoc)
    also have "\<dots> = adj V ** ((adj V ** V) ** V)" unfolding WV by (simp only: matrix_mul_assoc)
    finally show ?thesis unfolding U by (simp add: U)
  qed
  have "trace (W ** R) = (\<sigma> * \<sigma>') * of_nat CARD('d)" unfolding R mult_mscale WC trace_mscale by (simp add: trace_def mat_def)
  moreover have "trace (W ** R) = 0"
  proof -
    have "W ** R = mscale (c * \<sigma>') (W ** commutator (outer (e i) (e p)) VV) + mscale (c' * \<sigma>) (W ** commutator V (outer (e q) (e p))) - mscale (\<sigma> * \<sigma>') (W ** commutator ?E VV)"
      unfolding R_def N matrix_diff_mult matrix_add_ldistrib commutator_scale mult_mscale mscale_arith ..
    thus ?thesis by (simp only: trace_add trace_sub trace_mscale trace_commutator[OF W1] trace_commutator[OF W2]) simp
  qed
  ultimately show False using s by simp
qed

end
