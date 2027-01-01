theory Conference_Graphs
  imports Simplex_Decompositions
begin

section \<open>Conference graphs solve the equations for the squared overlaps\<close>

lemma expand_overlaps: "(1 - c) * ((1 - c) * e + c - s * x) + (1 - c) * (c + s * x) + E * (c * c) - s * s * (E * e - 1)
    = ((1 - c) * (1 - c)) * e - E * (s * s) * e + (2 * (1 - c) * c + E * (c * c) + s * s)" for c e s x E :: real
  by algebra

text \<open>The equations of \<open>squared_overlaps\<close> are necessary and not sufficient.  Let $S$ be the Seidel matrix of a conference
graph on $d^2$ vertices: $S$ has entries $0$ on the diagonal and $\pm1$ elsewhere, $SJ=JS=0$, and $S^2=d^2I-J$.\<close>

theorem conference_graph_overlaps:
  fixes S :: "'v::finite \<Rightarrow> 'v \<Rightarrow> real" and t D :: real
  assumes V: "real CARD('v) = D\<^sup>2" and D: "2 \<le> D" and t: "- 1 \<le> t * D" "t \<le> 1" "t \<noteq> 0"
    and diag: "\<And>j. S j j = 0" and off: "\<And>j k. j \<noteq> k \<Longrightarrow> S j k = 1 \<or> S j k = - 1"
    and sums: "\<And>j. (\<Sum>m\<in>UNIV. S j m) = 0" "\<And>k. (\<Sum>m\<in>UNIV. S m k) = 0"
    and sq: "\<And>j k. (\<Sum>m\<in>UNIV. S j m * S m k) = (if j = k then D\<^sup>2 else 0) - 1"
  defines "u \<equiv> \<bar>tau D t\<bar>"
  shows "\<exists>\<sigma>\<ge>0. cosh \<sigma> = 1 / ((D + 1) * u) \<and>
    (let A = (\<lambda>j k. if j = k then 1 else u * exp (S j k * \<sigma>)); B = (\<lambda>j k. if j = k then 1 else u * exp (- S j k * \<sigma>)) in
      (\<forall>j k. j \<noteq> k \<longrightarrow> A j k * B j k = (tau D t)\<^sup>2) \<and>
      (\<forall>j k. (\<Sum>m\<in>UNIV. A j m * B m k) = (if j = k then D\<^sup>2 * (tau D t)\<^sup>2 else 0) + (1 - (tau D t)\<^sup>2)))"
proof -
  have "- 1 \<le> t"
  proof (rule ccontr)
    assume "\<not> - 1 \<le> t"
    hence "t * D < (- 1) * D" using D by (intro mult_strict_right_mono) auto
    thus False using t(1) D by linarith
  qed
  hence Dt: "D + t > 0" using D by linarith
  have u0: "u > 0" unfolding u_def tau_def using Dt t(3) by simp
  have "(D + 1) * \<bar>t\<bar> \<le> D + t"
  proof (cases "0 \<le> t")
    case True
    have "D * t \<le> D * 1" using t(2) D by (intro mult_left_mono) auto
    thus ?thesis using True by (simp add: algebra_simps)
  next
    case False
    have "- t \<le> 1 / 2" 
    proof (rule ccontr)
      assume "\<not> - t \<le> 1 / 2"
      hence "t * D < (- 1 / 2) * D" using D by (intro mult_strict_right_mono) auto
      thus False using t(1) D by linarith
    qed
    hence "1 - 2 * t \<le> D" using D by linarith
    moreover have "(D + 1) * \<bar>t\<bar> = - (t * D) - t" using False by (simp add: algebra_simps)
    ultimately show ?thesis using t(1) by linarith
  qed
  hence "(D + 1) * u \<le> 1" unfolding u_def tau_def using Dt by (simp add: field_simps)
  moreover have "0 < (D + 1) * u" using u0 D by simp
  ultimately have c1: "1 \<le> 1 / ((D + 1) * u)" by (simp only: le_divide_eq_1_pos)
  define \<sigma> where "\<sigma> = arcosh (1 / ((D + 1) * u))"
  have ch: "cosh \<sigma> = 1 / ((D + 1) * u)" and s0: "0 \<le> \<sigma>" unfolding \<sigma>_def using c1 by (simp_all add: cosh_arcosh_real arcosh_nonneg_real)
  define c s where "c = u * cosh \<sigma>" and "s = u * sinh \<sigma>"
  have c: "c * (D + 1) = 1" unfolding c_def ch using u0 D by simp
  have cs: "c * c - s * s = u * u"
  proof -
    have "c * c - s * s = u * u * ((cosh \<sigma>)\<^sup>2 - (sinh \<sigma>)\<^sup>2)" unfolding c_def s_def power2_eq_square by (simp add: algebra_simps)
    thus ?thesis unfolding hyperbolic_pythagoras[of \<sigma>] by simp
  qed
  have uu: "u * u = (tau D t)\<^sup>2" by (simp add: u_def power2_eq_square)
  define A B where "A = (\<lambda>j k. if j = k then 1 else u * exp (S j k * \<sigma>))" and "B = (\<lambda>j k. if j = k then 1 else u * exp (- S j k * \<sigma>))"
  have e: "u * exp \<sigma> = c + s" "u * exp (- \<sigma>) = c - s"
    unfolding c_def s_def cosh_def sinh_def by (simp_all add: field_simps)
  have A: "A j k = (1 - c) * (if j = k then 1 else 0) + c + s * S j k" for j k using off[of j k] e diag[of j] by (auto simp: A_def)
  have B: "B j k = (1 - c) * (if j = k then 1 else 0) + c - s * S j k" for j k using off[of j k] e diag[of j] by (auto simp: B_def)
  have "A j k * B j k = (tau D t)\<^sup>2" if "j \<noteq> k" for j k
  proof -
    have "A j k * B j k = u * u * exp (S j k * \<sigma> + - S j k * \<sigma>)" using that unfolding A_def B_def exp_add by simp
    thus ?thesis using uu by simp
  qed
  moreover have "(\<Sum>m\<in>UNIV. A j m * B m k) = (if j = k then D\<^sup>2 * (tau D t)\<^sup>2 else 0) + (1 - (tau D t)\<^sup>2)" for j k
  proof -
    let ?e = "if j = k then 1 else 0 :: real"
    have "A j m * B m k = (if m = j then (1 - c) * B j k else 0) + (if m = k then (1 - c) * (c + s * S j k) else 0) + (c * c + c * s * S j m - c * s * S m k - s * s * (S j m * S m k))" for m
      unfolding A B[of m k] by (cases "m = j"; cases "m = k") (simp_all add: B algebra_simps)
    hence "(\<Sum>m\<in>UNIV. A j m * B m k) = (1 - c) * B j k + (1 - c) * (c + s * S j k) + (D\<^sup>2 * (c * c) + c * s * (\<Sum>m\<in>UNIV. S j m) - c * s * (\<Sum>m\<in>UNIV. S m k) - s * s * (\<Sum>m\<in>UNIV. S j m * S m k))"
      by (simp only: sum.distrib sum_subtractf sum_distrib_left[symmetric]) (simp add: V)
    also have "\<dots> = (1 - c) * ((1 - c) * ?e + c - s * S j k) + (1 - c) * (c + s * S j k) + D\<^sup>2 * (c * c) - s * s * (D\<^sup>2 * ?e - 1)"
      unfolding B sums sq by simp
    also have "\<dots> = ?e * (D\<^sup>2 * (u * u)) + (1 - u * u)"
    proof -
      have "(1 - c) * (1 - c) = D\<^sup>2 * (c * c)" using c by algebra
      moreover have "2 * (1 - c) * c + D\<^sup>2 * (c * c) + s * s = 1 - u * u" using c cs by algebra
      moreover have "(1 - c) * ((1 - c) * ?e + c - s * S j k) + (1 - c) * (c + s * S j k) + D\<^sup>2 * (c * c) - s * s * (D\<^sup>2 * ?e - 1)
          = ((1 - c) * (1 - c)) * ?e - D\<^sup>2 * (s * s) * ?e + (2 * (1 - c) * c + D\<^sup>2 * (c * c) + s * s)"
        by (rule expand_overlaps)
      moreover have "D\<^sup>2 * (c * c) * ?e - D\<^sup>2 * (s * s) * ?e = ?e * (D\<^sup>2 * (u * u))" unfolding cs[symmetric] by (simp only: ring_distribs mult_ac)
      ultimately show ?thesis by (simp only:)
    qed
    finally show ?thesis unfolding uu by simp
  qed
  ultimately have "(\<forall>j k. j \<noteq> k \<longrightarrow> A j k * B j k = (tau D t)\<^sup>2) \<and>
      (\<forall>j k. (\<Sum>m\<in>UNIV. A j m * B m k) = (if j = k then D\<^sup>2 * (tau D t)\<^sup>2 else 0) + (1 - (tau D t)\<^sup>2))" by (intro conjI allI impI)
  thus ?thesis unfolding Let_def A_def B_def by (intro exI[of _ \<sigma>] conjI s0 ch) (erule conjunct1, erule conjunct2)
qed

end
