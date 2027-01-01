theory Decomposition_Paths
  imports Dimension_Two Dimension_Three Powers_Of_Two Limit_At_One
begin

section \<open>Decompositions that depend continuously on $t$\<close>

text \<open>A path on $[a,1]$: continuous vectors $x_k(t),y_k(t)$ with $\Phi_t(X)=\sum_kR_kXR_k^*$, $R_k=x_k(t)y_k(t)^*$, and
$x_k(1)=y_k(1)$.\<close>

definition decomposition_path :: "real \<Rightarrow> (real \<Rightarrow> 'd \<times> 'd \<Rightarrow> complex ^ 'd::finite) \<Rightarrow> (real \<Rightarrow> 'd \<times> 'd \<Rightarrow> complex ^ 'd) \<Rightarrow> bool" where
  "decomposition_path a x y \<longleftrightarrow> (\<forall>k. continuous_on {a..1} (\<lambda>t. x t k)) \<and> (\<forall>k. continuous_on {a..1} (\<lambda>t. y t k)) \<and> x 1 = y 1 \<and>
     (\<forall>t\<in>{a..1}. \<forall>X. depolarizing_map t X = (\<Sum>k\<in>UNIV. outer (x t k) (y t k) ** X ** adj (outer (x t k) (y t k))))"

lemma continuous_pauli_orbit: "continuous_on S \<xi> \<Longrightarrow> continuous_on S (\<lambda>t. pauli_orbit p \<omega> a b (\<xi> t))"
  unfolding pauli_orbit_def by (intro continuous_on_vec_lambda continuous_intros)

lemma continuous_special_vector: "continuous_on S c \<Longrightarrow> continuous_on S (\<lambda>t. special_vector z (c t))"
  unfolding special_vector_def
proof (intro continuous_on_vec_lambda)
  fix i assume "continuous_on S c"
  thus "continuous_on S (\<lambda>t. if i = z then 1 + c t else 1)" by (cases "i = z") (auto intro: continuous_intros)
qed

lemma outer_scaled: "outer (r *\<^sub>R x) (r *\<^sub>R y) = (r * r) *\<^sub>R outer x y" for x y :: "complex ^ 'd"
  by (simp add: outer_def vec_eq_iff scaleR_conv_of_real[of _ "_ :: complex"] mult_ac)

lemma pauli_orbit_scaled: "pauli_orbit p \<omega> a b (r *\<^sub>R x) = r *\<^sub>R pauli_orbit p \<omega> a b x"
  by (simp add: pauli_orbit_def vec_eq_iff scaleR_conv_of_real[where 'a = complex] mult_ac)

text \<open>A path whose vectors are the orbits of one continuous pair.\<close>

definition pauli_path :: "('d \<Rightarrow> 'd \<Rightarrow> 'd) \<Rightarrow> ('d \<Rightarrow> 'd \<Rightarrow> real) \<Rightarrow> real \<Rightarrow> (real \<Rightarrow> complex ^ 'd::finite) \<Rightarrow> (real \<Rightarrow> complex ^ 'd) \<Rightarrow> bool" where
  "pauli_path p \<omega> a \<xi> \<eta> \<longleftrightarrow> continuous_on {a..1} \<xi> \<and> continuous_on {a..1} \<eta> \<and>
     decomposition_path a (\<lambda>t k. pauli_orbit p \<omega> (fst k) (snd k) (\<xi> t)) (\<lambda>t k. pauli_orbit p \<omega> (fst k) (snd k) (\<eta> t))"

lemma path_from_orbit:
  fixes \<xi> \<eta> :: "real \<Rightarrow> complex ^ 'd::finite"
  assumes a: "- 1 / real CARD('d) \<le> a" and d: "2 \<le> CARD('d)" and c: "continuous_on {a..1} \<xi>" "continuous_on {a..1} \<eta>" and e: "\<xi> 1 = \<eta> 1"
    and S: "\<And>t X. a \<le> t \<Longrightarrow> t \<le> 1 \<Longrightarrow> depolarizing_map t X = (\<Sum>(a, b)\<in>UNIV. (let R = sqrt ((real CARD('d) + t) / real CARD('d)) *\<^sub>R
      outer (pauli_orbit p \<omega> a b (\<xi> t)) (pauli_orbit p \<omega> a b (\<eta> t)) in R ** X ** adj R))"
    and r: "\<And>t. r t = sqrt (sqrt ((real CARD('d) + t) / real CARD('d)))"
  shows "pauli_path p \<omega> a (\<lambda>t. r t *\<^sub>R \<xi> t) (\<lambda>t. r t *\<^sub>R \<eta> t)"
proof -
  let ?D = "real CARD('d)"
  define x y where "x t k = r t *\<^sub>R pauli_orbit p \<omega> (fst k) (snd k) (\<xi> t)" and "y t k = r t *\<^sub>R pauli_orbit p \<omega> (fst k) (snd k) (\<eta> t)" for t k
  have cr: "continuous_on {a..1} r" unfolding r by (intro continuous_intros) simp
  have "continuous_on {a..1} (\<lambda>t. x t k)" "continuous_on {a..1} (\<lambda>t. y t k)" for k
    unfolding x_def y_def by (intro continuous_on_scaleR cr continuous_pauli_orbit c)+
  moreover have "x 1 = y 1" unfolding x_def y_def e ..
  moreover have "depolarizing_map t X = (\<Sum>k\<in>UNIV. outer (x t k) (y t k) ** X ** adj (outer (x t k) (y t k)))" if t: "t \<in> {a..1}" for t X
  proof -
    have "- 1 \<le> - 1 / ?D" using d by (simp add: field_simps)
    moreover have "2 \<le> ?D" using d by simp
    ultimately have "0 \<le> ?D + t" using t a unfolding atLeastAtMost_iff by linarith
    hence "r t * r t = sqrt ((?D + t) / ?D)" unfolding r by simp
    hence "outer (x t k) (y t k) = sqrt ((?D + t) / ?D) *\<^sub>R outer (pauli_orbit p \<omega> (fst k) (snd k) (\<xi> t)) (pauli_orbit p \<omega> (fst k) (snd k) (\<eta> t))" for k
      unfolding x_def y_def outer_scaled by simp
    thus ?thesis using S[of t X] t by (simp add: Let_def case_prod_unfold)
  qed
  ultimately have "decomposition_path a x y" unfolding decomposition_path_def by blast
  thus ?thesis unfolding pauli_path_def pauli_orbit_scaled x_def[abs_def] y_def[abs_def] by (intro conjI continuous_on_scaleR cr c)
qed

subsection \<open>Dimension eight\<close>

text \<open>Both vectors are multiples of $(-1\pm2\sqrt{1-t}+2i\sqrt t,1,\dots,1)$.\<close>

theorem path_dimension_eight:
  assumes G: "binary_group p (z :: 8) \<omega>"
  shows "\<exists>r r'. pauli_path p \<omega> 0 (\<lambda>t. r t *\<^sub>R special_vector z (Complex (2 * sqrt (1 - t) - 2) (2 * sqrt t)))
    (\<lambda>t. r' t *\<^sub>R special_vector z (Complex (- (2 + 2 * sqrt (1 - t))) (2 * sqrt t)))"
proof -
  define h q :: "real \<Rightarrow> real" where "h t = 2 * sqrt (1 - t)" and "q t = 2 * sqrt t" for t
  define \<xi> \<eta> where "\<xi> t = (1 / sqrt (12 - 2 * h t)) *\<^sub>R special_vector z (Complex (h t - 2) (q t))"
    and "\<eta> t = (1 / sqrt (12 + 2 * h t)) *\<^sub>R special_vector z (Complex (- (2 + h t)) (q t))" for t :: real
  have h: "0 \<le> h t" "h t \<le> 2" if "0 \<le> t" "t \<le> 1" for t :: real using that by (simp_all add: h_def)
  have ch: "continuous_on {0..1} h" "continuous_on {0..1} q" unfolding h_def q_def by (intro continuous_intros)+
  have cont: "continuous_on {0..1} \<xi>" "continuous_on {0..1} \<eta>"
    unfolding \<xi>_def \<eta>_def by (intro continuous_on_scaleR continuous_special_vector continuous_on_Complex continuous_intros ch; use h in \<open>force simp: less_le_not_le\<close>)+
  have e: "\<xi> 1 = \<eta> 1" by (simp add: \<xi>_def \<eta>_def h_def)
  have "pauli_path p \<omega> 0 (\<lambda>t. sqrt (sqrt ((real CARD(8) + t) / real CARD(8))) *\<^sub>R \<xi> t) (\<lambda>t. sqrt (sqrt ((real CARD(8) + t) / real CARD(8))) *\<^sub>R \<eta> t)"
  proof (rule path_from_orbit[OF _ _ cont e])
    fix t :: real and X assume t: "0 \<le> t" "t \<le> 1"
    have h2: "(h t)\<^sup>2 = 4 - 4 * t" and q2: "(q t)\<^sup>2 = 4 * t" using t by (simp_all add: h_def q_def power_mult_distrib)
    have d: "real CARD(8) = 8" by simp
    show "depolarizing_map t X = (\<Sum>(a, b)\<in>UNIV. (let R = sqrt ((real CARD(8) + t) / real CARD(8)) *\<^sub>R outer (pauli_orbit p \<omega> a b (\<xi> t)) (pauli_orbit p \<omega> a b (\<eta> t)) in R ** X ** adj R))"
      unfolding \<xi>_def \<eta>_def
    proof (rule special_vector_sum[OF G, where K = "16 * t"])
      show "(2 * Re (Complex (h t - 2) (q t)) + (cmod (Complex (h t - 2) (q t)))\<^sup>2) * (2 * Re (Complex (- (2 + h t)) (q t)) + (cmod (Complex (- (2 + h t)) (q t)))\<^sup>2) = 16 * t"
        unfolding cmod_Complex_sq complex.sel using h2 q2 by algebra
      show "(real CARD(8) + 2 * Re (Complex (h t - 2) (q t))) * (real CARD(8) + 2 * Re (Complex (- (2 + h t)) (q t))) = 16 * t"
        unfolding d complex.sel using h2 by algebra
      show "4 * Re (Complex (h t - 2) (q t)) * Re (Complex (- (2 + h t)) (q t)) = 16 * t" unfolding complex.sel using h2 by algebra
      show "4 * Im (Complex (h t - 2) (q t)) * Im (Complex (- (2 + h t)) (q t)) = 16 * t" unfolding complex.sel using q2 by algebra
      show "12 - 2 * h t = real CARD(8) + 2 * Re (Complex (h t - 2) (q t)) + (cmod (Complex (h t - 2) (q t)))\<^sup>2"
        unfolding cmod_Complex_sq complex.sel d using h2 q2 by algebra
      show "12 + 2 * h t = real CARD(8) + 2 * Re (Complex (- (2 + h t)) (q t)) + (cmod (Complex (- (2 + h t)) (q t)))\<^sup>2"
        unfolding cmod_Complex_sq complex.sel d using h2 q2 by algebra
      show "12 - 2 * h t > 0" "12 + 2 * h t > 0" "real CARD(8) + t > 0" using h[OF t] t by simp_all
      show "t * ((12 - 2 * h t) * (12 + 2 * h t)) = (real CARD(8) + t) * (16 * t)" unfolding d using h2 by algebra
    qed
  qed simp_all
  hence "pauli_path p \<omega> 0 (\<lambda>t. (sqrt (sqrt ((real CARD(8) + t) / real CARD(8))) * (1 / sqrt (12 - 2 * (2 * sqrt (1 - t))))) *\<^sub>R special_vector z (Complex (2 * sqrt (1 - t) - 2) (2 * sqrt t)))
      (\<lambda>t. (sqrt (sqrt ((real CARD(8) + t) / real CARD(8))) * (1 / sqrt (12 + 2 * (2 * sqrt (1 - t))))) *\<^sub>R special_vector z (Complex (- (2 + 2 * sqrt (1 - t))) (2 * sqrt t)))"
    unfolding \<xi>_def \<eta>_def h_def q_def scaleR_scaleR .
  thus ?thesis by (intro exI)
qed

corollary decomposition_path_eight: "\<exists>x y :: real \<Rightarrow> 8 \<times> 8 \<Rightarrow> complex ^ 8. decomposition_path 0 x y"
proof -
  have "CARD(8) = 2 ^ 3" by simp
  then obtain p and z :: 8 and \<omega> where "binary_group p z \<omega>" using binary_group_exists by blast
  from path_dimension_eight[OF this] show ?thesis unfolding pauli_path_def by blast
qed

subsection \<open>Dimension two\<close>

lemma continuous_bloch:
  shows "continuous_on {- 1 / 2..1} bloch_tau" "continuous_on {- 1 / 2..1} bloch_u2" "continuous_on {- 1 / 2..1} bloch_v" "continuous_on {- 1 / 2..1} bloch_v'"
proof -
  show t: "continuous_on {- 1 / 2..1} bloch_tau" unfolding bloch_tau_def by (intro continuous_intros) auto
  show u: "continuous_on {- 1 / 2..1} bloch_u2" unfolding bloch_u2_def by (intro continuous_intros t) simp
  show "continuous_on {- 1 / 2..1} bloch_v'" unfolding bloch_v'_def
  proof (intro continuous_intros t u ballI)
    fix s assume "s \<in> {- 1 / 2..1 :: real}"
    thus "bloch_u2 s \<noteq> 0" using bloch_parameters(10)[of s] by auto
  qed
  have "bloch_u2 0 = 1 / 2" by (simp add: bloch_u2_def bloch_tau_def)
  have "continuous_on ({- 1 / 2..0} \<union> {0..1}) (\<lambda>s. if s < 0 then - sqrt (1 - 2 * bloch_u2 s) else sqrt (1 - 2 * bloch_u2 s))"
  proof (rule continuous_on_cases)
    show "continuous_on {- 1 / 2..0} (\<lambda>s. - sqrt (1 - 2 * bloch_u2 s))" "continuous_on {0..1} (\<lambda>s. sqrt (1 - 2 * bloch_u2 s))"
      by (intro continuous_intros continuous_on_subset[OF u]; simp)+
    show "\<forall>x. x \<in> {- 1 / 2..0} \<and> \<not> x < 0 \<or> x \<in> {0..1} \<and> x < 0 \<longrightarrow> - sqrt (1 - 2 * bloch_u2 x) = sqrt (1 - 2 * bloch_u2 x)"
    proof (intro allI impI)
      fix x :: real assume "x \<in> {- 1 / 2..0} \<and> \<not> x < 0 \<or> x \<in> {0..1} \<and> x < 0"
      hence "x = 0" by auto
      thus "- sqrt (1 - 2 * bloch_u2 x) = sqrt (1 - 2 * bloch_u2 x)" using \<open>bloch_u2 0 = 1 / 2\<close> by simp
    qed
  qed simp_all
  moreover have "{- 1 / 2..0} \<union> {0..1} = {- 1 / 2..1 :: real}" by auto
  moreover have "(\<lambda>s. if s < 0 then - sqrt (1 - 2 * bloch_u2 s) else sqrt (1 - 2 * bloch_u2 s)) = bloch_v" by (simp add: bloch_v_def fun_eq_iff)
  ultimately show "continuous_on {- 1 / 2..1} bloch_v" by (simp only:)
qed

theorem path_dimension_two:
  assumes G: "binary_group p (z :: 2) \<omega>"
  shows "\<exists>\<xi> \<eta>. pauli_path p \<omega> (- 1 / 2) \<xi> \<eta>"
proof -
  define u w where "u t = sqrt (bloch_u2 t)" and "w t = bloch_tau t / u t" for t
  define r r' where "r t = 1 / (1 - u t)" and "r' t = 1 / (1 - w t)" for t
  define \<xi> \<eta> where "\<xi> t = (1 / sqrt (2 * r t)) *\<^sub>R special_vector z (Complex (bloch_v t * r t - 1) (u t * r t))"
    and "\<eta> t = (1 / sqrt (2 * r' t)) *\<^sub>R special_vector z (Complex (bloch_v' t * r' t - 1) (w t * r' t))" for t
  have P: "1 / 2 \<le> u t" "u t < 1" "w t < 1" if "t \<in> {- 1 / 2..1}" for t using bloch_parameters(3-5)[of t] that unfolding u_def w_def by simp_all
  have cu: "continuous_on {- 1 / 2..1} u" unfolding u_def by (intro continuous_intros continuous_bloch)
  have cw: "continuous_on {- 1 / 2..1} w" unfolding w_def by (intro continuous_intros continuous_bloch cu) (use P in force)
  have cr: "continuous_on {- 1 / 2..1} r" unfolding r_def by (intro continuous_intros cu) (use P in force)
  have cr': "continuous_on {- 1 / 2..1} r'" unfolding r'_def by (intro continuous_intros cw) (use P in force)
  have rp: "r t > 0" "r' t > 0" if "t \<in> {- 1 / 2..1}" for t using P[OF that] by (simp_all add: r_def r'_def)
  have cont: "continuous_on {- 1 / 2..1} \<xi>" "continuous_on {- 1 / 2..1} \<eta>"
    unfolding \<xi>_def \<eta>_def by (intro continuous_on_scaleR continuous_special_vector continuous_on_Complex continuous_intros cr cr' cu cw continuous_bloch; use rp in force)+
  have e: "\<xi> 1 = \<eta> 1"
  proof -
    have a: "bloch_tau 1 = 1 / 3" by (simp add: bloch_tau_def)
    have b: "bloch_u2 1 = 1 / 3" by (simp add: bloch_u2_def a power2_eq_square)
    have "bloch_v 1 = sqrt (1 / 3)" "bloch_v' 1 = sqrt (1 / 3)" by (simp_all add: bloch_v_def bloch_v'_def a b power2_eq_square)
    moreover have "w 1 = u 1" unfolding w_def u_def a b by (rule real_div_sqrt) simp
    ultimately show ?thesis by (simp add: \<xi>_def \<eta>_def r_def r'_def)
  qed
  have "pauli_path p \<omega> (- 1 / 2) (\<lambda>t. sqrt (sqrt ((real CARD(2) + t) / real CARD(2))) *\<^sub>R \<xi> t) (\<lambda>t. sqrt (sqrt ((real CARD(2) + t) / real CARD(2))) *\<^sub>R \<eta> t)"
  proof (rule path_from_orbit[OF _ _ cont e])
    fix t :: real and X assume t: "- 1 / 2 \<le> t" "t \<le> 1"
    note Q = bloch_parameters[OF t]
    show "depolarizing_map t X = (\<Sum>(a, b)\<in>UNIV. (let R = sqrt ((real CARD(2) + t) / real CARD(2)) *\<^sub>R outer (pauli_orbit p \<omega> a b (\<xi> t)) (pauli_orbit p \<omega> a b (\<eta> t)) in R ** X ** adj R))"
      unfolding \<xi>_def \<eta>_def r_def r'_def w_def u_def by (rule bloch_sum[OF G Q(6,7,4,5,8,9,9,2,1)])
  qed simp_all
  thus ?thesis by blast
qed

subsection \<open>Dimension three\<close>

definition three_tau :: "real \<Rightarrow> real" where
  "three_tau s = (1 - s) * (1 + s) * (1 + 2 * s) / ((s\<^sup>2 + 2) * (3 * s\<^sup>2 + 4 * s + 2))"

lemma three_denominator: "0 < (s\<^sup>2 + 2) * (3 * s\<^sup>2 + 4 * s + 2)" for s :: real
proof -
  have "3 * s\<^sup>2 + 4 * s + 2 = 3 * (s + 2 / 3)\<^sup>2 + 2 / 3" by (simp add: power2_eq_square algebra_simps)
  thus ?thesis by (simp add: add_nonneg_pos)
qed

lemma three_tau_strict_mono:
  assumes "1 - sqrt 3 \<le> a" "a < b" "b \<le> 0"
  shows "three_tau a < three_tau b"
proof (rule DERIV_pos_imp_increasing_open[OF assms(2)])
  fix s assume s: "a < s" "s < b"
  let ?N = "(s\<^sup>2 + 2) * (3 * s\<^sup>2 + 4 * s + 2)"
  let ?d = "6 * s * (s + 2) * (s\<^sup>2 - 2 * s - 2) * (s\<^sup>2 + s + 1) / ?N\<^sup>2"
  have N: "?N \<noteq> 0" by (metis less_irrefl three_denominator)
  have "((\<lambda>s. (1 - s) * (1 + s) * (1 + 2 * s) / ((s\<^sup>2 + 2) * (3 * s\<^sup>2 + 4 * s + 2))) has_real_derivative
      (((- 1) * (1 + s) * (1 + 2 * s) + (1 - s) * (1 + 2 * s) + (1 - s) * (1 + s) * 2) * ?N - (1 - s) * (1 + s) * (1 + 2 * s) * (2 * s * (3 * s\<^sup>2 + 4 * s + 2) + (s\<^sup>2 + 2) * (6 * s + 4))) / (?N * ?N)) (at s)"
  proof (rule DERIV_divide[where f = "\<lambda>s. (1 - s) * (1 + s) * (1 + 2 * s)" and g = "\<lambda>s. (s\<^sup>2 + 2) * (3 * s\<^sup>2 + 4 * s + 2)", OF _ _ N])
    show "((\<lambda>s. (1 - s) * (1 + s) * (1 + 2 * s)) has_real_derivative ((- 1) * (1 + s) * (1 + 2 * s) + (1 - s) * (1 + 2 * s) + (1 - s) * (1 + s) * 2)) (at s)"
      by (auto intro!: derivative_eq_intros simp: algebra_simps)
    show "((\<lambda>s. (s\<^sup>2 + 2) * (3 * s\<^sup>2 + 4 * s + 2)) has_real_derivative (2 * s * (3 * s\<^sup>2 + 4 * s + 2) + (s\<^sup>2 + 2) * (6 * s + 4))) (at s)"
      by (auto intro!: derivative_eq_intros simp: algebra_simps power2_eq_square)
  qed
  also have "((- 1) * (1 + s) * (1 + 2 * s) + (1 - s) * (1 + 2 * s) + (1 - s) * (1 + s) * 2) * ?N - (1 - s) * (1 + s) * (1 + 2 * s) * (2 * s * (3 * s\<^sup>2 + 4 * s + 2) + (s\<^sup>2 + 2) * (6 * s + 4))
      = 6 * s * (s + 2) * (s\<^sup>2 - 2 * s - 2) * (s\<^sup>2 + s + 1)" by algebra
  finally have "DERIV three_tau s :> ?d" unfolding three_tau_def[abs_def] power2_eq_square[of ?N] .
  moreover have "0 < ?d"
  proof -
    have "sqrt 3 < 2" by (rule real_less_lsqrt) simp_all
    hence s2: "s < 0" "- 1 < s" using s assms by linarith+
    have "1 - s < sqrt 3" using s assms by linarith
    hence "(1 - s)\<^sup>2 < (sqrt 3)\<^sup>2" using s2 by (intro power_strict_mono) simp_all
    hence "s\<^sup>2 - 2 * s - 2 < 0" by (simp add: power2_eq_square algebra_simps)
    moreover have "0 < s\<^sup>2 + s + 1" using s2 zero_le_power2[of s] by linarith
    moreover have "6 * s * (s + 2) < 0" using s2 by (simp add: mult_neg_pos)
    ultimately have "0 < 6 * s * (s + 2) * (s\<^sup>2 - 2 * s - 2) * (s\<^sup>2 + s + 1)" by (intro mult_pos_pos mult_neg_neg)
    thus ?thesis using N by simp
  qed
  ultimately show "\<exists>y. DERIV three_tau s :> y \<and> 0 < y" by blast
next
  show "continuous_on {a..b} three_tau" unfolding three_tau_def[abs_def]
    by (intro continuous_intros ballI) (use three_denominator in \<open>metis less_irrefl\<close>)
qed

text \<open>The parameter $s$ is a continuous function of $t$.\<close>

lemma three_parameter:
  "\<exists>g. continuous_on {- 1 / 3..1} g \<and> strict_mono_on {- 1 / 3..1} g \<and> g (- 1 / 3) = 1 - sqrt 3 \<and> g 1 = 0 \<and> (\<forall>t\<in>{- 1 / 3..1}. three_tau (g t) = t / (3 + t))"
proof -
  let ?I = "{1 - sqrt 3..0}"
  define T where "T s = 3 * three_tau s / (1 - three_tau s)" for s
  have cont: "continuous_on ?I three_tau" unfolding three_tau_def[abs_def]
    by (intro continuous_intros ballI) (use three_denominator in \<open>metis less_irrefl\<close>)
  have t0: "three_tau 0 = 1 / 4" by (simp add: three_tau_def)
  have le: "three_tau s \<le> 1 / 4" if "s \<in> ?I" for s using three_tau_strict_mono[of s 0] that t0 by (cases "s = 0") auto
  have inj: "inj_on three_tau ?I"
  proof (rule inj_onI)
    fix a b assume "a \<in> ?I" "b \<in> ?I" "three_tau a = three_tau b"
    thus "a = b" using three_tau_strict_mono[of a b] three_tau_strict_mono[of b a] by (cases a b rule: linorder_cases) auto
  qed
  have cT: "continuous_on ?I T" unfolding T_def by (intro continuous_intros cont) (use le in force)
  have tau_of_T: "T s / (3 + T s) = three_tau s" if "s \<in> ?I" for s
  proof -
    have "1 - three_tau s > 0" using le[OF that] by linarith
    hence "3 + T s = 3 / (1 - three_tau s)" unfolding T_def by (simp add: field_simps)
    thus ?thesis using \<open>1 - three_tau s > 0\<close> unfolding T_def by simp
  qed
  have iT: "inj_on T ?I"
  proof (rule inj_onI)
    fix a b assume ab: "a \<in> ?I" "b \<in> ?I" "T a = T b"
    hence "three_tau a = three_tau b" using tau_of_T[OF ab(1)] tau_of_T[OF ab(2)] by (simp only:)
    thus "a = b" using inj_onD[OF inj _ ab(1,2)] by blast
  qed
  define g where "g = the_inv_into ?I T"
  have gT: "g (T s) = s" if "s \<in> ?I" for s unfolding g_def by (rule the_inv_into_f_f[OF iT that])
  have cg: "continuous_on (T ` ?I) g" by (rule continuous_on_inv[OF cT]) (use gT in simp_all)
  have left: "1 - sqrt 3 \<in> ?I" "T (1 - sqrt 3) = - 1 / 3"
  proof -
    show "1 - sqrt 3 \<in> ?I" by simp
    have r: "(1 - sqrt 3)\<^sup>2 = 2 * (1 - sqrt 3) + 2" by (simp add: power2_eq_square algebra_simps)
    have "8 * ((1 - s) * (1 + s) * (1 + 2 * s)) = - ((s\<^sup>2 + 2) * (3 * s\<^sup>2 + 4 * s + 2))" if "s\<^sup>2 = 2 * s + 2" for s :: real using that by algebra
    from this[OF r] have "three_tau (1 - sqrt 3) = - 1 / 8" unfolding three_tau_def using three_denominator[of "1 - sqrt 3"] by (simp add: field_simps)
    thus "T (1 - sqrt 3) = - 1 / 3" unfolding T_def by simp
  qed
  have im: "{- 1 / 3..1} \<subseteq> T ` ?I"
  proof
    fix t :: real assume t: "t \<in> {- 1 / 3..1}"
    have "1 \<le> sqrt 3" by simp
    have "T 0 = 1" unfolding T_def t0 by simp
    hence "\<exists>s\<ge>1 - sqrt 3. s \<le> 0 \<and> T s = t" using t \<open>1 \<le> sqrt 3\<close> left(2) by (intro IVT' cT) auto
    thus "t \<in> T ` ?I" by auto
  qed
  from cg im have "continuous_on {- 1 / 3..1} g" by (rule continuous_on_subset)
  moreover have "g 1 = 0" using gT[of 0] unfolding T_def t0 by simp
  moreover have "g (- 1 / 3) = 1 - sqrt 3" using gT[OF left(1)] unfolding left(2) .
  moreover have G: "three_tau (g t) = t / (3 + t)" "g t \<in> ?I" if tI: "t \<in> {- 1 / 3..1}" for t
  proof -
    obtain s where "s \<in> ?I" "t = T s" using im tI by (metis imageE subsetD)
    thus "three_tau (g t) = t / (3 + t)" "g t \<in> ?I" using gT tau_of_T by simp_all
  qed
  moreover have "strict_mono_on {- 1 / 3..1} g"
  proof (rule strict_mono_onI, rule ccontr)
    fix a b :: real assume ab: "a \<in> {- 1 / 3..1}" "b \<in> {- 1 / 3..1}" "a < b" "\<not> g a < g b"
    have "three_tau (g b) \<le> three_tau (g a)" using three_tau_strict_mono[of "g b" "g a"] G(2)[OF ab(1)] G(2)[OF ab(2)] ab(4) by (cases "g a = g b") auto
    hence "b / (3 + b) \<le> a / (3 + a)" unfolding G(1)[OF ab(1)] G(1)[OF ab(2)] .
    thus False using ab by (simp add: field_simps)
  qed
  ultimately show ?thesis by blast
qed

text \<open>The vectors are the Weyl--Heisenberg orbits of multiples of $(s,1,1)$ and $(-s,1+s,1+s)$, and $s$ increases with $t$.\<close>

theorem path_dimension_three:
  "\<exists>s q. continuous_on {- 1 / 3..1} s \<and> strict_mono_on {- 1 / 3..1} s \<and> s (- 1 / 3) = 1 - sqrt 3 \<and> s 1 = 0 \<and>
     (\<forall>t\<in>{- 1 / 3..1}. three_tau (s t) = t / (3 + t)) \<and> continuous_on {- 1 / 3..1} q \<and>
     decomposition_path (- 1 / 3)
       (\<lambda>t k. \<chi> i. root3 (snd k * i) * of_real (q t * (if i - fst k = 0 then s t else 1)))
       (\<lambda>t k. \<chi> i. root3 (snd k * i) * of_real (q t * (if i - fst k = 0 then - s t else 1 + s t)))"
proof -
  obtain g where g: "continuous_on {- 1 / 3..1} g" "g 1 = 0" and mono: "strict_mono_on {- 1 / 3..1} g" "g (- 1 / 3) = 1 - sqrt 3"
    and g3: "\<And>t. t \<in> {- 1 / 3..1} \<Longrightarrow> three_tau (g t) = t / (3 + t)" using three_parameter by blast
  define N where "N s = (s\<^sup>2 + 2) * (3 * s\<^sup>2 + 4 * s + 2)" for s :: real
  define \<rho> where "\<rho> t = sqrt ((3 + t) / N (g t))" for t
  define q where "q t = sqrt (\<rho> t * (1 / sqrt 3))" for t
  define x y where "x t k = (\<chi> i. root3 (snd k * i) * of_real (q t * (if i - fst k = 0 then g t else 1)))"
    and "y t k = (\<chi> j. root3 (snd k * j) * of_real (q t * (if j - fst k = 0 then - g t else 1 + g t)))" for t and k :: "3 \<times> 3"
  have N: "0 < N s" for s unfolding N_def by (rule three_denominator)
  have cN: "continuous_on {- 1 / 3..1} (\<lambda>t. N (g t))" unfolding N_def by (intro continuous_intros g(1))
  have cq: "continuous_on {- 1 / 3..1} q" unfolding q_def \<rho>_def by (intro continuous_intros cN ballI) (use N in \<open>metis less_irrefl\<close>)
  have "continuous_on {- 1 / 3..1} (\<lambda>t. x t k)" "continuous_on {- 1 / 3..1} (\<lambda>t. y t k)" for k
  proof -
    have branch: "continuous_on {- 1 / 3..1} (\<lambda>t. if P then g t else 1)" "continuous_on {- 1 / 3..1} (\<lambda>t. if P then - g t else 1 + g t)" for P
    proof -
      have "continuous_on {- 1 / 3..1} (\<lambda>t. - g t)" "continuous_on {- 1 / 3..1} (\<lambda>t. 1 + g t)" by (intro continuous_intros g(1))+
      thus "continuous_on {- 1 / 3..1} (\<lambda>t. if P then g t else 1)" "continuous_on {- 1 / 3..1} (\<lambda>t. if P then - g t else 1 + g t)"
        by (cases P; simp only: if_True if_False g(1) continuous_on_const)+
    qed
    show "continuous_on {- 1 / 3..1} (\<lambda>t. x t k)" unfolding x_def
      by (intro continuous_on_vec_lambda continuous_on_mult continuous_on_of_real continuous_on_const cq branch)
    show "continuous_on {- 1 / 3..1} (\<lambda>t. y t k)" unfolding y_def
      by (intro continuous_on_vec_lambda continuous_on_mult continuous_on_of_real continuous_on_const cq branch)
  qed
  moreover have "x 1 = y 1" unfolding x_def y_def g(2) minus_zero add_0_right ..
  moreover have "depolarizing_map t X = (\<Sum>k\<in>UNIV. outer (x t k) (y t k) ** X ** adj (outer (x t k) (y t k)))" if t: "t \<in> {- 1 / 3..1}" for t X
  proof -
    have t3: "3 + t > 0" using t by simp
    have s: "t * (((g t)\<^sup>2 + 2) * (3 * (g t)\<^sup>2 + 4 * g t + 2)) = (3 + t) * ((1 - g t) * (1 + g t) * (1 + 2 * g t))"
      using g3[OF t] N[of "g t"] t3 unfolding three_tau_def N_def[symmetric] by (simp add: field_simps)
    have "0 \<le> \<rho> t" unfolding \<rho>_def using N[of "g t"] t3 by simp
    hence qq: "q t * q t = \<rho> t * (1 / sqrt 3)" unfolding q_def by simp
    have R: "outer (x t (a, b)) (y t (a, b)) = outer (\<chi> i. root3 (b * i) * of_real (sqrt ((3 + t) / (((g t)\<^sup>2 + 2) * (3 * (g t)\<^sup>2 + 4 * g t + 2))) * (if i - a = 0 then g t else 1)))
      (\<chi> j. root3 (b * j) * of_real (if j - a = 0 then - g t else 1 + g t) * of_real (1 / sqrt 3))" for a b
    proof -
      have "of_real (q t) * of_real (q t) = complex_of_real (\<rho> t) * of_real (1 / sqrt 3)" unfolding of_real_mult[symmetric] qq ..
      hence "root3 (b * i) * (of_real (q t) * f) * (cnj (root3 (b * j)) * (of_real (q t) * f')) = root3 (b * i) * (of_real (\<rho> t) * f) * (cnj (root3 (b * j)) * f' * of_real (1 / sqrt 3))" for i j f f' by algebra
      thus ?thesis unfolding \<rho>_def[symmetric, unfolded N_def] outer_def vec_eq_iff x_def y_def fst_conv snd_conv vec_lambda_beta complex_cnj_mult complex_cnj_complex_of_real of_real_mult by blast
    qed
    show ?thesis unfolding orbit_sum_three[OF s t3] Let_def R[symmetric] case_prod_unfold prod.collapse ..
  qed
  ultimately have "decomposition_path (- 1 / 3) x y" unfolding decomposition_path_def by blast
  hence "decomposition_path (- 1 / 3) (\<lambda>t k. \<chi> i. root3 (snd k * i) * of_real (q t * (if i - fst k = 0 then g t else 1)))
       (\<lambda>t k. \<chi> i. root3 (snd k * i) * of_real (q t * (if i - fst k = 0 then - g t else 1 + g t)))"
    unfolding x_def[abs_def] y_def[abs_def] .
  thus ?thesis using g g3 mono cq by blast
qed

end
