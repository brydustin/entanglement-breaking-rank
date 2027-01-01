theory Transitive_Decompositions
  imports Weyl_Invariant_Decompositions Matrices_Fixing_Terms Prime_Power_Groups
    Entanglement_Breaking_Rank.Qubit_Systems Entanglement_Breaking_Rank.Hermitian_Expansion
begin

section \<open>Symmetries of a decomposition\<close>

text \<open>The unitary matrix $U$ maps the term $x_ky_k^*$ to a multiple of the term with the index $\pi(k)$.\<close>

definition vector_symmetry :: "('n \<Rightarrow> complex ^ 'd::finite) \<Rightarrow> ('n \<Rightarrow> complex ^ 'd) \<Rightarrow> complex ^ 'd ^ 'd \<Rightarrow> ('n \<Rightarrow> 'n) \<Rightarrow> bool" where
  "vector_symmetry x y U \<pi> \<longleftrightarrow> adj U ** U = mat 1 \<and> bij \<pi> \<and>
     (\<forall>k. \<exists>a b. cmod a = 1 \<and> cmod b = 1 \<and> U *v x k = a *s x (\<pi> k) \<and> U *v y k = b *s y (\<pi> k))"

lemma vector_symmetry_id: "vector_symmetry x y (mat 1) id"
  unfolding vector_symmetry_def
proof (intro conjI allI)
  have "adj (mat 1 :: complex ^ 'd::finite ^ 'd) = mat 1" by (simp add: adj_def mat_def vec_eq_iff)
  thus "adj (mat 1 :: complex ^ 'd::finite ^ 'd) ** mat 1 = mat 1" by simp
  show "bij id" by (rule bij_id)
  show "\<exists>a b. cmod a = 1 \<and> cmod b = 1 \<and> mat 1 *v x k = a *s x (id k) \<and> mat 1 *v y k = b *s y (id k)" for k
    by (intro exI[of _ 1]) simp
qed

lemma vector_symmetry_comp:
  assumes "vector_symmetry x y U \<pi>" "vector_symmetry x y V \<rho>"
  shows "vector_symmetry x y (U ** V) (\<pi> \<circ> \<rho>)"
  unfolding vector_symmetry_def
proof (intro conjI allI)
  have U: "adj U ** U = mat 1" "adj V ** V = mat 1" using assms unfolding vector_symmetry_def by blast+
  have "adj (U ** V) ** (U ** V) = adj V ** (adj U ** U) ** V" by (simp only: adj_mult matrix_mul_assoc)
  thus "adj (U ** V) ** (U ** V) = mat 1" unfolding U by (simp add: U)
  show "bij (\<pi> \<circ> \<rho>)" using assms unfolding vector_symmetry_def by (blast intro: bij_comp)
  fix k
  obtain a b where 1: "cmod a = 1" "cmod b = 1" "V *v x k = a *s x (\<rho> k)" "V *v y k = b *s y (\<rho> k)" using assms(2) unfolding vector_symmetry_def by blast
  obtain a' b' where 2: "cmod a' = 1" "cmod b' = 1" "U *v x (\<rho> k) = a' *s x (\<pi> (\<rho> k))" "U *v y (\<rho> k) = b' *s y (\<pi> (\<rho> k))" using assms(1) unfolding vector_symmetry_def by blast
  show "\<exists>a b. cmod a = 1 \<and> cmod b = 1 \<and> (U ** V) *v x k = a *s x ((\<pi> \<circ> \<rho>) k) \<and> (U ** V) *v y k = b *s y ((\<pi> \<circ> \<rho>) k)"
    by (intro exI[of _ "a * a'"] exI[of _ "b * b'"])
      (simp add: 1 2 norm_mult vec.scale vec.scale_scale flip: matrix_vector_mul_assoc)
qed

lemma vector_symmetry_adj:
  assumes U: "vector_symmetry x y U \<pi>"
  shows "vector_symmetry x y (adj U) (inv_into UNIV \<pi>)"
  unfolding vector_symmetry_def
proof (intro conjI allI)
  have U1: "adj U ** U = mat 1" and b: "bij \<pi>" using U unfolding vector_symmetry_def by blast+
  show "adj (adj U) ** adj U = mat 1" using U1 by (simp add: matrix_left_right_inverse)
  show "bij (inv_into UNIV \<pi>)" by (rule bij_imp_bij_inv[OF b])
  fix k
  let ?j = "inv_into UNIV \<pi> k"
  have j: "\<pi> ?j = k" using b by (simp add: bij_is_surj surj_f_inv_f)
  have "\<exists>a b. cmod a = 1 \<and> cmod b = 1 \<and> U *v x ?j = a *s x (\<pi> ?j) \<and> U *v y ?j = b *s y (\<pi> ?j)" using U unfolding vector_symmetry_def by blast
  then obtain a b where 1: "cmod a = 1" "cmod b = 1" "U *v x ?j = a *s x k" "U *v y ?j = b *s y k" unfolding j by blast
  have s: "adj U *v w = cnj a *s v" if "U *v v = a *s w" "cmod a = 1" for v w a
  proof -
    have "v = a *s (adj U *v w)" using arg_cong[OF that(1), of "\<lambda>u. adj U *v u"] by (simp add: matrix_vector_mul_assoc U1 vec.scale)
    hence "cnj a *s v = (a * cnj a) *s (adj U *v w)" by (metis mult.commute vec.scale_scale)
    thus ?thesis using complex_norm_square[of a] that(2) by simp
  qed
  show "\<exists>a b. cmod a = 1 \<and> cmod b = 1 \<and> adj U *v x k = a *s x ?j \<and> adj U *v y k = b *s y ?j"
    using s[OF 1(3,1)] s[OF 1(4,2)] 1(1,2) by (intro exI[of _ "cnj a"] exI[of _ "cnj b"]) simp
qed

context
  fixes x y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite" and t :: real
  assumes N: "normal_decomposition t x y" and t0: "t \<noteq> 0" and t1: "t < 1" and tm: "- 1 < t" and d2: "2 \<le> CARD('d)"
begin

lemma tau_bounds: "tau CARD('d) t \<noteq> 0" "\<bar>tau CARD('d) t\<bar> \<noteq> 1" and sum_pos: "real CARD('d) + t > 0"
proof -
  have d: "2 \<le> real CARD('d)" using d2 by simp
  show p: "real CARD('d) + t > 0" using d tm by linarith
  show "tau CARD('d) t \<noteq> 0" using p t0 by (simp add: tau_def)
  show "\<bar>tau CARD('d) t\<bar> \<noteq> 1"
  proof
    assume "\<bar>tau CARD('d) t\<bar> = 1"
    hence "\<bar>t\<bar> = real CARD('d) + t" using p by (simp add: tau_def abs_divide)
    thus False using d tm t1 by linarith
  qed
qed

lemma same_permutation:
  assumes U: "vector_symmetry x y U \<pi>" and V: "vector_symmetry x y V \<pi>"
  shows "\<exists>s. \<forall>v. U *v v = s *s (V *v v)"
proof -
  have b: "inv_into UNIV \<pi> \<circ> \<pi> = id" and V1: "V ** adj V = mat 1" using V unfolding vector_symmetry_def by (auto simp: bij_is_inj matrix_left_right_inverse)
  have W: "vector_symmetry x y (adj V ** U) id" using vector_symmetry_comp[OF vector_symmetry_adj[OF V] U] unfolding b .
  hence "\<forall>k. \<exists>a. (adj V ** U) *v x k = a *s x k" unfolding vector_symmetry_def by auto
  then obtain a where a: "\<And>k. (adj V ** U) *v x k = a k *s x k" by metis
  obtain s where s: "adj V ** U = mat s" using scalar_if_fixes_terms[OF N t0 _ a] W unfolding vector_symmetry_def by blast
  have "U *v v = s *s (V *v v)" for v
  proof -
    have "U = V ** (adj V ** U)" unfolding matrix_mul_assoc V1 by simp
    hence "U *v v = V *v (mat s *v v)" unfolding s by (metis matrix_vector_mul_assoc)
    also have "mat s *v v = s *s v" by (simp add: vec_eq_iff matrix_vector_mult_def mat_def if_distrib if_distribR cong: if_cong)
    finally show ?thesis by (simp add: vec.scale)
  qed
  thus ?thesis by blast
qed

lemma symmetry_phase:
  assumes U: "vector_symmetry x y U \<pi>"
  shows "\<exists>c. \<forall>k. \<exists>a b. cmod a = 1 \<and> cmod b = 1 \<and> a * cnj b = c \<and> U *v x k = a *s x (\<pi> k) \<and> U *v y k = b *s y (\<pi> k)"
proof -
  note n = normal_decompositionD[OF N]
  have U1: "adj U ** U = mat 1" and i: "inj \<pi>" using U unfolding vector_symmetry_def by (auto simp: bij_is_inj)
  obtain a b where 1: "\<And>k. cmod (a k) = 1" "\<And>k. cmod (b k) = 1" "\<And>k. U *v x k = a k *s x (\<pi> k)" "\<And>k. U *v y k = b k *s y (\<pi> k)"
    using U unfolding vector_symmetry_def by metis
  have u: "z * cnj z = 1" if "cmod z = 1" for z using complex_norm_square[of z] that by simp
  have "a j * cnj (b j) = a k * cnj (b k)" if jk: "j \<noteq> k" for j k
  proof -
    have "\<pi> j \<noteq> \<pi> k" using i jk by (simp add: inj_eq)
    have "complex_of_real (tau CARD('d) t) = cinner (U *v x j) (U *v x k) * cinner (U *v y k) (U *v y j)" unfolding unitary_cinner[OF U1] n(4)[OF jk] ..
    also have "\<dots> = cnj (a j * cnj (b j)) * (a k * cnj (b k)) * (cinner (x (\<pi> j)) (x (\<pi> k)) * cinner (y (\<pi> k)) (y (\<pi> j)))"
      unfolding 1 cinner_scale_left cinner_scale_right by (simp add: mult_ac)
    finally have "cnj (a j * cnj (b j)) * (a k * cnj (b k)) = 1" unfolding n(4)[OF \<open>\<pi> j \<noteq> \<pi> k\<close>] using tau_bounds(1) by simp
    moreover have "(a j * cnj (b j)) * cnj (a j * cnj (b j)) = 1" by (rule u) (simp add: norm_mult 1)
    ultimately show ?thesis by algebra
  qed
  hence "\<exists>c. \<forall>k. a k * cnj (b k) = c" by metis
  thus ?thesis using 1 by metis
qed

end

lemma clock_exists: "\<exists>\<omega> :: 5 \<Rightarrow> complex. clock \<omega>"
proof -
  define m where "m a = (LEAST n. (of_nat n :: 5) = a)" for a
  have "cis (2 * pi * real (m (of_nat n)) / 5) = cis (2 * pi * real n / 5)" for n
  proof -
    have m: "(of_nat (m (of_nat n)) :: 5) = of_nat n" "m (of_nat n) \<le> n" unfolding m_def by (rule LeastI[of _ n], simp, rule Least_le, simp)
    hence "(of_nat (n - m (of_nat n)) :: 5) = 0" by (simp add: of_nat_diff)
    hence "5 dvd n - m (of_nat n)" unfolding of_nat_zero_iff[OF p5] by simp
    then obtain q where q: "n = m (of_nat n) + 5 * q" using m(2) by (metis dvdE le_add_diff_inverse)
    have e: "2 * pi * real n / 5 = 2 * pi * real (m (of_nat n)) / 5 + 2 * pi * real q" by (subst (1) q) (simp add: field_simps)
    have "cis (2 * pi * real n / 5) = cis (2 * pi * real (m (of_nat n)) / 5) * cis (2 * pi * real q)" unfolding cis_mult by (rule arg_cong[OF e])
    also have "cis (2 * pi * real q) = 1" by (rule cis_multiple_2pi) simp
    finally show ?thesis by simp
  qed
  thus ?thesis unfolding clock_def by (intro exI[of _ "\<lambda>a. cis (2 * pi * real (m a) / 5)"]) simp
qed

theorem no_transitive_symmetries:
  fixes x y :: "5 \<times> 5 \<Rightarrow> complex ^ 5"
  assumes N: "normal_decomposition t x y" and t0: "t \<noteq> 0" and t1: "t < 1" and tm: "- 1 < t"
    and tr: "\<And>j k. \<exists>U \<pi>. vector_symmetry x y U \<pi> \<and> \<pi> j = k"
  shows False
proof -
  have d2: "2 \<le> CARD(5)" by simp
  note A = N t0 t1 tm d2
  note n = normal_decompositionD[OF N]
  define G where "G = {\<pi>. \<exists>U. vector_symmetry x y U \<pi>}"
  have G: "map_group G"
    unfolding map_group_def
  proof (intro conjI ballI)
    show "id \<in> G" unfolding G_def using vector_symmetry_id by blast
    show "f \<circ> g \<in> G" if "f \<in> G" "g \<in> G" for f g using that vector_symmetry_comp unfolding G_def by blast
    fix f assume "f \<in> G"
    then obtain U where U: "vector_symmetry x y U f" unfolding G_def by blast
    have "inv_into UNIV f \<in> G" unfolding G_def using vector_symmetry_adj[OF U] by blast
    moreover have "inv_into UNIV f \<circ> f = id \<and> f \<circ> inv_into UNIV f = id" 
    proof -
      have "bij f" using U unfolding vector_symmetry_def by blast
      thus ?thesis by (auto simp: fun_eq_iff bij_is_inj bij_is_surj surj_f_inv_f)
    qed
    ultimately show "\<exists>g\<in>G. g \<circ> f = id \<and> f \<circ> g = id" by blast
  qed
  have "\<exists>f\<in>G. f j = k" for j k using tr[of j k] unfolding G_def by blast
  moreover have "card (UNIV :: (5 \<times> 5) set) = 5 ^ 2" by simp
  ultimately obtain P z where P: "P \<subseteq> G" "\<And>j k. \<exists>f\<in>P. f j = k" and z: "z \<in> P" "z \<noteq> id" "\<And>g. g \<in> P \<Longrightarrow> g \<circ> z = z \<circ> g"
    using transitive_prime_power_group[OF G, of 5 2] by auto
  have "\<forall>f\<in>P. \<exists>U. vector_symmetry x y U f" using P(1) unfolding G_def by blast
  then obtain U where U: "\<And>f. f \<in> P \<Longrightarrow> vector_symmetry x y (U f) f" by metis
  have U1: "adj (U f) ** U f = mat 1" if "f \<in> P" for f using U[OF that] unfolding vector_symmetry_def by blast
  let ?Z = "U z"
  have com: "\<exists>s. \<forall>v. U g *v (?Z *v v) = s *s (?Z *v (U g *v v))" if g: "g \<in> P" for g
    using same_permutation[OF A vector_symmetry_comp[OF U[OF g] U[OF z(1)]] vector_symmetry_comp[OF U[OF z(1)] U[OF g], folded z(3)[OF g]]]
    by (simp add: matrix_vector_mul_assoc)
  show False
  proof (cases "\<forall>g\<in>P. \<forall>v. U g *v (?Z *v v) = ?Z *v (U g *v v)")
    case True
    fix k0 :: "5 \<times> 5"
    have "cinner (x k) (?Z *v x k) = cinner (x k0) (?Z *v x k0)" for k
    proof -
      obtain g where g: "g \<in> P" "g k0 = k" using P(2) by blast
      obtain a where a: "cmod a = 1" "U g *v x k0 = a *s x k" using U[OF g(1)] unfolding vector_symmetry_def g(2)[symmetric] by blast
      have "cinner (x k0) (?Z *v x k0) = cinner (U g *v x k0) (?Z *v (U g *v x k0))" using unitary_cinner[OF U1[OF g(1)], of "x k0" "?Z *v x k0"] True g(1) by simp
      also have "\<dots> = a * cnj a * cinner (x k) (?Z *v x k)" unfolding a(2) vec.scale cinner_scale_left cinner_scale_right by (simp only: mult_ac)
      also have "a * cnj a = 1" using complex_norm_square[of a] a(1) by simp
      finally show ?thesis by simp
    qed
    from scalar_if_constant_overlaps[OF N t0 sum_pos[OF A] this] obtain s where s: "?Z = mat s" by blast
    have sv: "?Z *v v = s *s v" for v unfolding s by (simp add: vec_eq_iff matrix_vector_mult_def mat_def if_distrib if_distribR cong: if_cong)
    obtain k where k: "z k \<noteq> k" using z(2) by (auto simp: fun_eq_iff)
    obtain a b where a: "cmod a = 1" "cmod b = 1" "?Z *v x k = a *s x (z k)" "?Z *v y k = b *s y (z k)" using U[OF z(1)] unfolding vector_symmetry_def by blast
    have m: "cmod (cinner u v) = 1" if "cinner u u = 1" "cinner v v = 1" "?Z *v u = a *s v" "cmod a = 1" for u v a
    proof -
      have "s * cinner u u = a * cinner u v" using that(3) unfolding sv by (metis cinner_scale_right)
      moreover have "cmod s = 1"
        using unit_vector_phase[OF that(1), of s] unitary_cinner[OF U1[OF z(1)], of u u] unfolding sv that(1) by blast
      ultimately show ?thesis using that(1,4) by (metis mult.right_neutral mult_cancel_right2 norm_mult norm_one)
    qed
    have "cmod (cinner (x k) (x (z k)) * cinner (y (z k)) (y k)) = 1"
      using m[OF n(1) n(1) a(3,1)] m[OF n(2) n(2) a(4,2)] cmod_cinner_commute[of "y (z k)" "y k"] by (simp add: norm_mult)
    thus False unfolding n(4)[OF k[symmetric]] using tau_bounds(2)[OF A] by simp
  next
    case False
    then obtain g v0 where g: "g \<in> P" "U g *v (?Z *v v0) \<noteq> ?Z *v (U g *v v0)" by blast
    obtain s where s: "\<And>v. U g *v (?Z *v v) = s *s (?Z *v (U g *v v))" using com[OF g(1)] by blast
    have s1: "s \<noteq> 1" using g(2) s[of v0] by auto
    obtain \<omega> :: "5 \<Rightarrow> complex" where \<omega>: "clock \<omega>" using clock_exists by blast
    obtain T :: "complex ^ 5 ^ 5" and d m l where T: "adj T ** T = mat 1" "d \<noteq> 0" "cmod m = 1" "cmod l = 1"
      "\<And>v. T *v (U g *v v) = m *s weyl \<omega> (1, 0) (T *v v)" "\<And>v. T *v (?Z *v v) = l *s weyl \<omega> (0, d) (T *v v)"
      using weyl_coordinates[OF \<omega> U1[OF g(1)] U1[OF z(1)] s1 s] by blast
    have pt: "\<exists>c. permutes_terms \<omega> (\<lambda>k. T *v x k) (\<lambda>k. T *v y k) h c"
      if V: "vector_symmetry x y V \<pi>" and m: "cmod m = 1" and e: "\<And>v. T *v (V *v v) = m *s weyl \<omega> h (T *v v)" for V \<pi> m h
    proof -
      obtain c where c: "\<And>k. \<exists>a b. cmod a = 1 \<and> cmod b = 1 \<and> a * cnj b = c \<and> V *v x k = a *s x (\<pi> k) \<and> V *v y k = b *s y (\<pi> k)"
        using symmetry_phase[OF A V] by blast
      have mm: "m * cnj m = 1" using complex_norm_square[of m] m by simp
      have w: "weyl \<omega> h (T *v v) = (cnj m * a) *s (T *v w)" if "V *v v = a *s w" for v w a
      proof -
        have "cnj m *s (T *v (V *v v)) = (m * cnj m) *s weyl \<omega> h (T *v v)" unfolding e by (simp add: vec.scale_scale mult.commute)
        thus ?thesis unfolding mm that by (simp add: vec.scale vec.scale_scale)
      qed
      have "permutes_terms \<omega> (\<lambda>k. T *v x k) (\<lambda>k. T *v y k) h c"
        unfolding permutes_terms_def[OF \<omega>]
      proof
        fix k
        obtain a b where a: "cmod a = 1" "cmod b = 1" "a * cnj b = c" "V *v x k = a *s x (\<pi> k)" "V *v y k = b *s y (\<pi> k)" using c[of k] by blast
        have "(cnj m * a) * cnj (cnj m * b) = (m * cnj m) * (a * cnj b)" by (simp add: mult_ac)
        hence "(cnj m * a) * cnj (cnj m * b) = c" unfolding mm a(3) by simp
        moreover have "cmod (cnj m * a) = 1" "cmod (cnj m * b) = 1" using m a(1,2) by (simp_all add: norm_mult)
        ultimately show "\<exists>l a b. cmod a = 1 \<and> cmod b = 1 \<and> a * cnj b = c \<and> weyl \<omega> h (T *v x k) = a *s (T *v x l) \<and> weyl \<omega> h (T *v y k) = b *s (T *v y l)"
          using w[OF a(4)] w[OF a(5)] by blast
      qed
      thus ?thesis ..
    qed
    obtain c1 where 1: "permutes_terms \<omega> (\<lambda>k. T *v x k) (\<lambda>k. T *v y k) (1, 0) c1" using pt[OF U[OF g(1)] T(3,5)] by blast
    obtain c2 where 2: "permutes_terms \<omega> (\<lambda>k. T *v x k) (\<lambda>k. T *v y k) (0, d) c2" using pt[OF U[OF z(1)] T(4,6)] by blast
    show False
    proof (rule no_weyl_invariant_terms[OF \<omega> _ _ _ _ t0 tm t1 1 2 T(2), where \<tau> = "tau CARD(5) t"])
      show "cinner (T *v x k) (T *v x k) = 1" "cinner (T *v y k) (T *v y k) = 1" for k unfolding unitary_cinner[OF T(1)] by (rule n)+
      show "cinner (T *v x j) (T *v x k) * cinner (T *v y k) (T *v y j) = of_real (tau CARD(5) t)" if "j \<noteq> k" for j k
        unfolding unitary_cinner[OF T(1)] by (rule n(4)[OF that])
      show "tau CARD(5) t = t / (5 + t)" by (simp add: tau_def)
    qed
  qed
qed

section \<open>The theorem for lists of matrices\<close>

text \<open>A decomposition is transitive if for all $j,k$ there is a unitary $U$ and a permutation $\pi$ with $\pi(j)=k$ such that
$UR_iU^*$ is a multiple of $R_{\pi(i)}$ for all $i$.\<close>

definition transitive_decomposition :: "(complex ^ 'd::finite ^ 'd) list \<Rightarrow> bool" where
  "transitive_decomposition Rs \<longleftrightarrow> (\<forall>j<length Rs. \<forall>k<length Rs. \<exists>U \<pi>. adj U ** U = mat 1 \<and> bij_betw \<pi> {..<length Rs} {..<length Rs} \<and> \<pi> j = k \<and>
     (\<forall>i<length Rs. \<exists>c. U ** Rs ! i ** adj U = mscale c (Rs ! \<pi> i)))"

lemma outer_multiple:
  assumes o: "outer u v = mscale c (outer u' v')" and n: "cinner u u = 1" "cinner v v = 1" "cinner u' u' = 1" "cinner v' v' = 1"
  shows "\<exists>a b. cmod a = 1 \<and> cmod b = 1 \<and> u = a *s u' \<and> v = b *s v'"
proof -
  have "u = (c * cinner v' v) *s u'" using arg_cong[OF o, of "\<lambda>M. M *v v"] unfolding mscale_vector cinner_outer n by (simp add: vec.scale_scale)
  moreover have "outer v u = mscale (cnj c) (outer v' u')"
  proof -
    have "outer v u $ i $ j = mscale (cnj c) (outer v' u') $ i $ j" for i j
      using arg_cong[OF o, of "\<lambda>M. cnj (M $ j $ i)"] by (simp add: outer_def mscale_def mult_ac)
    thus ?thesis by (simp add: vec_eq_iff)
  qed
  from arg_cong[OF this, of "\<lambda>M. M *v u"] have "v = (cnj c * cinner u' u) *s v'" unfolding mscale_vector cinner_outer n by (simp add: vec.scale_scale)
  moreover have "cmod a = 1" if "w = a *s w'" "cinner w w = 1" "cinner w' w' = 1" for a and w w' :: "complex ^ 'a"
    by (rule unit_vector_phase[OF that(3)]) (use that(1,2) in simp)
  ultimately show ?thesis using n by blast
qed

theorem no_transitive_decomposition:
  fixes Rs :: "(complex ^ 5 ^ 5) list"
  assumes K: "rank_one_kraus (depolarizing_map t) Rs" and len: "length Rs = 25" and t0: "t \<noteq> 0" and t1: "t < 1" and tl: "- 1 / 5 \<le> t"
  shows "\<not> transitive_decomposition Rs"
proof
  assume tr: "transitive_decomposition Rs"
  have len': "length Rs = CARD(5) * CARD(5)" using len by simp
  obtain c :: "5 \<times> 5 \<Rightarrow> nat" and x y where c: "bij_betw c UNIV {..<length Rs}" and xy: "\<And>m. Rs ! c m = outer (x m) (y m)" and dec: "square_decomposition t x y"
    using rank_one_kraus_vectors[OF K len'] by blast
  have tl': "- 1 \<le> t * real CARD(5)" and tm: "- 1 < t" and d2: "2 \<le> CARD(5)" using tl by simp_all
  obtain a b where ab: "\<And>k. a k \<noteq> 0" "\<And>k. b k \<noteq> 0" and N: "normal_decomposition t (\<lambda>k. a k *s x k) (\<lambda>k. b k *s y k)"
    using normal_decomposition_multiples[OF dec t0 t1 tl' d2] by blast
  note n = normal_decompositionD[OF N]
  show False
  proof (rule no_transitive_symmetries[OF N t0 t1 tm])
    fix j k :: "5 \<times> 5"
    have cl: "c m < length Rs" for m using bij_betw_apply[OF c, of m] by simp
    obtain U \<pi> where U: "adj U ** U = mat 1" "bij_betw \<pi> {..<length Rs} {..<length Rs}" "\<pi> (c j) = c k"
      and R: "\<And>i. i < length Rs \<Longrightarrow> \<exists>q. U ** Rs ! i ** adj U = mscale q (Rs ! \<pi> i)"
      using tr cl[of j] cl[of k] unfolding transitive_decomposition_def by blast
    define \<rho> where "\<rho> m = inv_into UNIV c (\<pi> (c m))" for m
    have b: "bij \<rho>"
    proof -
      have "\<rho> = inv_into UNIV c \<circ> (\<pi> \<circ> c)" by (simp add: \<rho>_def fun_eq_iff)
      thus ?thesis using bij_betw_trans[OF bij_betw_trans[OF c U(2)] bij_betw_inv_into[OF c]] by simp
    qed
    have cr: "c (\<rho> m) = \<pi> (c m)" for m unfolding \<rho>_def by (rule bij_betw_inv_into_right[OF c]) (use bij_betw_apply[OF U(2)] cl in simp)
    have "\<rho> j = k" unfolding \<rho>_def U(3) using c by (simp add: bij_betw_inv_into_left)
    moreover have "vector_symmetry (\<lambda>k. a k *s x k) (\<lambda>k. b k *s y k) U \<rho>"
      unfolding vector_symmetry_def
    proof (intro conjI allI U(1) b)
      fix m
      obtain q where q: "U ** outer (x m) (y m) ** adj U = mscale q (outer (x (\<rho> m)) (y (\<rho> m)))" using R[OF cl[of m]] unfolding cr[symmetric] xy by blast
      have oU: "outer (U *v u) (U *v v) = U ** outer u v ** adj U" for u v
      proof -
        have "outer (U *v u) (U *v v) = adj (U ** adj (U ** outer u v))" unfolding matrix_outer adj_outer matrix_outer adj_outer ..
        thus ?thesis by (simp add: adj_mult matrix_mul_assoc)
      qed
      have os: "outer (p *s u) (q *s v) = mscale (p * cnj q) (outer u v)" for p q and u v :: "complex ^ 5"
        by (simp add: outer_def mscale_def vec_eq_iff mult_ac)
      have "outer (U *v (a m *s x m)) (U *v (b m *s y m)) = mscale (a m * cnj (b m) * q) (outer (x (\<rho> m)) (y (\<rho> m)))"
        unfolding vec.scale os oU q by (simp add: vec_eq_iff mult_ac)
      also have "\<dots> = mscale (a m * cnj (b m) * q / (a (\<rho> m) * cnj (b (\<rho> m)))) (outer (a (\<rho> m) *s x (\<rho> m)) (b (\<rho> m) *s y (\<rho> m)))"
        unfolding os using ab by (simp add: vec_eq_iff)
      finally show "\<exists>p p'. cmod p = 1 \<and> cmod p' = 1 \<and> U *v (a m *s x m) = p *s (a (\<rho> m) *s x (\<rho> m)) \<and> U *v (b m *s y m) = p' *s (b (\<rho> m) *s y (\<rho> m))"
        by (rule outer_multiple) (simp_all only: unitary_cinner[OF U(1)] n(1,2))
    qed
    ultimately show "\<exists>U \<pi>. vector_symmetry (\<lambda>k. a k *s x k) (\<lambda>k. b k *s y k) U \<pi> \<and> \<pi> j = k" by blast
  qed
qed

end
