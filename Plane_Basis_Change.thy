theory Plane_Basis_Change
  imports Two_Kinds_Triples
begin

section \<open>Change of the basis of $\mathbb{C}^2$ and of the phases\<close>

definition change_basis :: "('k \<Rightarrow> complex ^ 2 ^ 'd::finite) \<Rightarrow> ('k \<Rightarrow> complex) \<Rightarrow> complex ^ 2 ^ 2 \<Rightarrow> 'k \<Rightarrow> complex ^ 2 ^ 'd" where
  "change_basis V c g k = (\<chi> i \<beta>. c k * (V k $ i $ 1 * g $ 1 $ \<beta> + V k $ i $ 2 * g $ 2 $ \<beta>))"

lemma unitary_2:
  fixes g :: "complex ^ 2 ^ 2"
  assumes "adj g ** g = mat 1" and "g ** adj g = mat 1"
  shows "cnj (g $ 1 $ \<alpha>) * g $ 1 $ \<beta> + cnj (g $ 2 $ \<alpha>) * g $ 2 $ \<beta> = (if \<alpha> = \<beta> then 1 else 0)"
    and "g $ \<alpha> $ 1 * cnj (g $ \<beta> $ 1) + g $ \<alpha> $ 2 * cnj (g $ \<beta> $ 2) = (if \<alpha> = \<beta> then 1 else 0)"
    and "(g $ 1 $ 1 * g $ 2 $ 2 - g $ 1 $ 2 * g $ 2 $ 1) * cnj (g $ 1 $ 1 * g $ 2 $ 2 - g $ 1 $ 2 * g $ 2 $ 1) = 1"
proof -
  have 1: "cnj (g $ 1 $ \<alpha>) * g $ 1 $ \<beta> + cnj (g $ 2 $ \<alpha>) * g $ 2 $ \<beta> = (if \<alpha> = \<beta> then 1 else 0)" for \<alpha> \<beta>
    using arg_cong[OF assms(1), of "\<lambda>A. A $ \<alpha> $ \<beta>"] by (simp add: mult_entry_2 adj_def mat_def)
  have 2: "g $ \<alpha> $ 1 * cnj (g $ \<beta> $ 1) + g $ \<alpha> $ 2 * cnj (g $ \<beta> $ 2) = (if \<alpha> = \<beta> then 1 else 0)" for \<alpha> \<beta>
    using arg_cong[OF assms(2), of "\<lambda>A. A $ \<alpha> $ \<beta>"] by (simp add: mult_entry_2 adj_def mat_def)
  show "cnj (g $ 1 $ \<alpha>) * g $ 1 $ \<beta> + cnj (g $ 2 $ \<alpha>) * g $ 2 $ \<beta> = (if \<alpha> = \<beta> then 1 else 0)" by (rule 1)
  show "g $ \<alpha> $ 1 * cnj (g $ \<beta> $ 1) + g $ \<alpha> $ 2 * cnj (g $ \<beta> $ 2) = (if \<alpha> = \<beta> then 1 else 0)" by (rule 2)
  have "(g $ 1 $ 1 * g $ 2 $ 2 - g $ 1 $ 2 * g $ 2 $ 1) * cnj (g $ 1 $ 1 * g $ 2 $ 2 - g $ 1 $ 2 * g $ 2 $ 1)
      = (g $ 1 $ 1 * cnj (g $ 1 $ 1) + g $ 1 $ 2 * cnj (g $ 1 $ 2)) * (g $ 2 $ 1 * cnj (g $ 2 $ 1) + g $ 2 $ 2 * cnj (g $ 2 $ 2))
       - (g $ 1 $ 1 * cnj (g $ 2 $ 1) + g $ 1 $ 2 * cnj (g $ 2 $ 2)) * (g $ 2 $ 1 * cnj (g $ 1 $ 1) + g $ 2 $ 2 * cnj (g $ 1 $ 2))"
    unfolding complex_cnj_diff complex_cnj_mult by algebra
  thus "(g $ 1 $ 1 * g $ 2 $ 2 - g $ 1 $ 2 * g $ 2 $ 1) * cnj (g $ 1 $ 1 * g $ 2 $ 2 - g $ 1 $ 2 * g $ 2 $ 1) = 1"
    unfolding 2 by simp
qed

lemma change_basis_product:
  "(adj (change_basis V c g j) ** change_basis V c g k) $ \<alpha> $ \<beta>
    = cnj (c j) * c k * (\<Sum>\<gamma>\<in>UNIV. \<Sum>\<gamma>'\<in>UNIV. cnj (g $ \<gamma> $ \<alpha>) * g $ \<gamma>' $ \<beta> * (adj (V j) ** V k) $ \<gamma> $ \<gamma>')"
  unfolding product_entry change_basis_def vec_lambda_beta sum_2 sum_distrib_left sum.distrib[symmetric]
    complex_cnj_mult complex_cnj_add
  by (rule sum.cong[OF refl]) algebra

lemma plane_frame_change:
  fixes V :: "'k::finite \<Rightarrow> complex ^ 2 ^ 'd::finite"
  assumes F: "plane_frame V" and g: "adj g ** g = mat 1" "g ** adj g = mat 1" and c: "\<And>k. c k * cnj (c k) = 1"
  shows "plane_frame (change_basis V c g)"
  unfolding plane_frame_def
proof (intro conjI allI)
  note G = unitary_2[OF g]
  let ?W = "change_basis V c g"
  show "adj (?W k) ** ?W k = mat 1" for k
  proof -
    have cc: "cnj (c k) * c k = 1" using c[of k] by (simp add: mult.commute)
    have "(adj (?W k) ** ?W k) $ \<alpha> $ \<beta> = (if \<alpha> = \<beta> then 1 else 0)" for \<alpha> \<beta>
      unfolding change_basis_product plane_frameD(1)[OF F] cc G(1)[symmetric] by (simp add: sum_2 mat_def)
    thus ?thesis by (simp add: vec_eq_iff mat_def)
  qed
  show "(\<Sum>k\<in>UNIV. ?W k $ i $ \<beta> * cnj (?W k $ i' $ \<beta>')) = (if i = i' \<and> \<beta> = \<beta>' then of_nat CARD('d) else 0)" for i \<beta> i' \<beta>'
  proof -
    have "?W k $ i $ \<beta> * cnj (?W k $ i' $ \<beta>') = (\<Sum>\<gamma>\<in>UNIV. \<Sum>\<gamma>'\<in>UNIV. g $ \<gamma> $ \<beta> * cnj (g $ \<gamma>' $ \<beta>') * (V k $ i $ \<gamma> * cnj (V k $ i' $ \<gamma>')))" for k
    proof -
      have "?W k $ i $ \<beta> * cnj (?W k $ i' $ \<beta>') = (c k * cnj (c k)) * (\<Sum>\<gamma>\<in>UNIV. \<Sum>\<gamma>'\<in>UNIV. g $ \<gamma> $ \<beta> * cnj (g $ \<gamma>' $ \<beta>') * (V k $ i $ \<gamma> * cnj (V k $ i' $ \<gamma>')))"
        unfolding change_basis_def vec_lambda_beta sum_2 complex_cnj_mult complex_cnj_add by algebra
      thus ?thesis unfolding c by simp
    qed
    hence "(\<Sum>k\<in>UNIV. ?W k $ i $ \<beta> * cnj (?W k $ i' $ \<beta>'))
        = (\<Sum>\<gamma>\<in>UNIV. \<Sum>\<gamma>'\<in>UNIV. g $ \<gamma> $ \<beta> * cnj (g $ \<gamma>' $ \<beta>') * (\<Sum>k\<in>UNIV. V k $ i $ \<gamma> * cnj (V k $ i' $ \<gamma>')))"
      unfolding sum_2 sum_distrib_left sum.distrib[symmetric] by (rule sum.cong[OF refl])
    also have "\<dots> = (if i = i' then of_nat CARD('d) * (cnj (g $ 1 $ \<beta>') * g $ 1 $ \<beta> + cnj (g $ 2 $ \<beta>') * g $ 2 $ \<beta>) else 0)"
      unfolding plane_frameD(2)[OF F] by (simp add: sum_2 algebra_simps)
    finally show ?thesis unfolding G(1) by auto
  qed
  show "(\<Sum>k\<in>UNIV. ?W k $ i $ \<beta> * ?W k $ j $ \<beta>' * cnj (minor2 (?W k) p q))
        = sgn2 \<beta> \<beta>' * of_real (real CARD('d) / (real CARD('d) - 1))
          * ((if i = p \<and> j = q then 1 else 0) - (if i = q \<and> j = p then 1 else 0))" (is "?l = _ * ?r * ?m") for i j \<beta> \<beta>' p q
  proof -
    let ?D = "g $ 1 $ 1 * g $ 2 $ 2 - g $ 1 $ 2 * g $ 2 $ 1"
    have "?W k $ i $ \<beta> * ?W k $ j $ \<beta>' * cnj (minor2 (?W k) p q)
        = (\<Sum>\<gamma>\<in>UNIV. \<Sum>\<gamma>'\<in>UNIV. cnj ?D * (g $ \<gamma> $ \<beta> * g $ \<gamma>' $ \<beta>') * (V k $ i $ \<gamma> * V k $ j $ \<gamma>' * cnj (minor2 (V k) p q)))" for k
    proof -
      have "?W k $ i $ \<beta> * ?W k $ j $ \<beta>' * cnj (minor2 (?W k) p q)
          = (c k * cnj (c k))\<^sup>2 * (\<Sum>\<gamma>\<in>UNIV. \<Sum>\<gamma>'\<in>UNIV. cnj ?D * (g $ \<gamma> $ \<beta> * g $ \<gamma>' $ \<beta>') * (V k $ i $ \<gamma> * V k $ j $ \<gamma>' * cnj (minor2 (V k) p q)))"
        unfolding change_basis_def minor2_def vec_lambda_beta sum_2 complex_cnj_mult complex_cnj_add complex_cnj_diff by algebra
      thus ?thesis unfolding c by simp
    qed
    hence "?l = (\<Sum>\<gamma>\<in>UNIV. \<Sum>\<gamma>'\<in>UNIV. cnj ?D * (g $ \<gamma> $ \<beta> * g $ \<gamma>' $ \<beta>') * (\<Sum>k\<in>UNIV. V k $ i $ \<gamma> * V k $ j $ \<gamma>' * cnj (minor2 (V k) p q)))"
      unfolding sum_2 sum_distrib_left sum.distrib[symmetric] by (rule sum.cong[OF refl])
    also have "\<dots> = cnj ?D * (g $ 1 $ \<beta> * g $ 2 $ \<beta>' - g $ 2 $ \<beta> * g $ 1 $ \<beta>') * (?r * ?m)"
    proof -
      have sv: "sgn2 1 1 = 0" "sgn2 1 2 = 1" "sgn2 2 1 = - 1" "sgn2 2 2 = 0" by (simp_all add: sgn2_def)
      have G: "D * a * (0 * r * m) + D * b * (1 * r * m) + (D * c * (- 1 * r * m) + D * d * (0 * r * m)) = D * (b - c) * (r * m)" for D a b c d r m :: complex
        by algebra
      show ?thesis unfolding plane_frameD(3)[OF F] sum_2 sv by (rule G)
    qed
    also have "g $ 1 $ \<beta> * g $ 2 $ \<beta>' - g $ 2 $ \<beta> * g $ 1 $ \<beta>' = sgn2 \<beta> \<beta>' * ?D"
      using exhaust_2[of \<beta>] exhaust_2[of \<beta>'] by (elim disjE) (simp_all add: sgn2_def algebra_simps)
    also have "cnj ?D * (sgn2 \<beta> \<beta>' * ?D) * (?r * ?m) = (?D * cnj ?D) * (sgn2 \<beta> \<beta>' * ?r * ?m)"
      by (simp only: mult_ac)
    finally show ?thesis unfolding G(3) by simp
  qed
qed

subsection \<open>The matrices $Z_{jk}$ in the new basis\<close>

definition quad_form :: "complex ^ 2 ^ 2 \<Rightarrow> complex ^ 2 \<Rightarrow> complex" where
  "quad_form Z \<xi> = (\<Sum>\<alpha>\<in>UNIV. \<Sum>\<beta>\<in>UNIV. cnj (\<xi> $ \<alpha>) * Z $ \<alpha> $ \<beta> * \<xi> $ \<beta>)"

definition vector_condition :: "real \<Rightarrow> complex ^ 2 \<Rightarrow> complex ^ 2 \<Rightarrow> ('k \<Rightarrow> 'k \<Rightarrow> real) \<Rightarrow> ('k \<Rightarrow> 'k \<Rightarrow> real ^ 3) \<Rightarrow> bool" where
  "vector_condition \<tau> \<xi> \<eta> s n \<longleftrightarrow> (\<forall>j k. j \<noteq> k \<longrightarrow>
     quad_form (pauli_mat (s j k) (n j k)) \<xi> * quad_form (pauli_mat (s j k) (n j k)) \<eta> = of_real \<tau>)"

definition pauli_vector :: "complex ^ 2 ^ 2 \<Rightarrow> real ^ 3" where
  "pauli_vector Z = vector [Re (Z $ 2 $ 1), Im (Z $ 2 $ 1), Re (Z $ 1 $ 1 - Z $ 2 $ 2) / 2]"

lemma conjugate_entries:
  "(adj (g :: complex ^ 2 ^ 2) ** Z ** g) $ \<alpha> $ \<beta> = (\<Sum>\<gamma>\<in>UNIV. \<Sum>\<gamma>'\<in>UNIV. cnj (g $ \<gamma> $ \<alpha>) * g $ \<gamma>' $ \<beta> * Z $ \<gamma> $ \<gamma>')"
  unfolding mult_entry_2 adj_def vec_lambda_beta sum_2 by algebra

lemma conjugate_pauli:
  fixes g :: "complex ^ 2 ^ 2" and s :: real and n :: "real ^ 3"
  assumes g: "adj g ** g = mat 1" "g ** adj g = mat 1"
  defines "Z' \<equiv> adj g ** pauli_mat s n ** g"
  shows "Z' = pauli_mat s (pauli_vector Z')" and "pauli_vector Z' \<bullet> pauli_vector Z' = n \<bullet> n"
proof -
  note G = unitary_2[OF g]
  let ?Z = "pauli_mat s n"
  have h: "cnj (Z' $ \<alpha> $ \<beta>) = Z' $ \<beta> $ \<alpha>" for \<alpha> \<beta>
    unfolding Z'_def conjugate_entries sum_2 complex_cnj_add complex_cnj_mult complex_cnj_cnj pauli_mat_cnj by algebra
  have im: "Im (Z' $ \<alpha> $ \<alpha>) = 0" for \<alpha> using arg_cong[OF h[of \<alpha> \<alpha>], of Im] by simp
  have tr: "Z' $ 1 $ 1 + Z' $ 2 $ 2 = of_real (2 / 3 * s)"
  proof -
    have "Z' $ 1 $ 1 + Z' $ 2 $ 2 = (g $ 1 $ 1 * cnj (g $ 1 $ 1) + g $ 1 $ 2 * cnj (g $ 1 $ 2)) * ?Z $ 1 $ 1 + (g $ 2 $ 1 * cnj (g $ 1 $ 1) + g $ 2 $ 2 * cnj (g $ 1 $ 2)) * ?Z $ 1 $ 2
       + (g $ 1 $ 1 * cnj (g $ 2 $ 1) + g $ 1 $ 2 * cnj (g $ 2 $ 2)) * ?Z $ 2 $ 1 + (g $ 2 $ 1 * cnj (g $ 2 $ 1) + g $ 2 $ 2 * cnj (g $ 2 $ 2)) * ?Z $ 2 $ 2"
      unfolding Z'_def conjugate_entries sum_2 by algebra
    also have "\<dots> = ?Z $ 1 $ 1 + ?Z $ 2 $ 2" unfolding G(2) by simp
    also have "\<dots> = of_real (2 / 3 * s)" unfolding pauli_mat_entries by (simp add: complex_eq_iff)
    finally show ?thesis .
  qed
  have dt: "Z' $ 1 $ 1 * Z' $ 2 $ 2 - Z' $ 1 $ 2 * Z' $ 2 $ 1 = of_real (s\<^sup>2 / 9 - n \<bullet> n)"
  proof -
    have "Z' $ 1 $ 1 * Z' $ 2 $ 2 - Z' $ 1 $ 2 * Z' $ 2 $ 1 = ((g $ 1 $ 1 * g $ 2 $ 2 - g $ 1 $ 2 * g $ 2 $ 1) * cnj (g $ 1 $ 1 * g $ 2 $ 2 - g $ 1 $ 2 * g $ 2 $ 1))
        * (?Z $ 1 $ 1 * ?Z $ 2 $ 2 - ?Z $ 1 $ 2 * ?Z $ 2 $ 1)"
      unfolding Z'_def conjugate_entries sum_2 complex_cnj_diff complex_cnj_mult by algebra
    also have "\<dots> = of_real (s\<^sup>2 / 9 - n \<bullet> n)"
      unfolding G(3) pauli_mat_entries by (simp add: complex_eq_iff inner_vec_def sum_3 power2_eq_square algebra_simps)
    finally show ?thesis .
  qed
  have r: "Re (Z' $ 1 $ 1) + Re (Z' $ 2 $ 2) = 2 / 3 * s" using arg_cong[OF tr, of Re] by simp
  have c12: "Z' $ 1 $ 2 = cnj (Z' $ 2 $ 1)" by (rule h[symmetric])
  have v: "pauli_vector Z' $ 1 = Re (Z' $ 2 $ 1)" "pauli_vector Z' $ 2 = Im (Z' $ 2 $ 1)" "pauli_vector Z' $ 3 = (Re (Z' $ 1 $ 1) - Re (Z' $ 2 $ 2)) / 2"
    by (simp_all add: pauli_vector_def)
  show "Z' = pauli_mat s (pauli_vector Z')"
  proof -
    have "x = s / 3 + (x - y) / 2" "y = s / 3 - (x - y) / 2" if "x + y = 2 / 3 * s" for x y :: real
      using that by (simp_all add: field_simps)
    from this[OF r] show ?thesis
      unfolding matrix_eq_2 pauli_mat_entries v c12 using im by (simp add: complex_eq_iff)
  qed
  have A: "Re (Z' $ 1 $ 1) * Re (Z' $ 2 $ 2) - ((Re (Z' $ 2 $ 1))\<^sup>2 + (Im (Z' $ 2 $ 1))\<^sup>2) = s\<^sup>2 / 9 - n \<bullet> n"
    using arg_cong[OF dt, of Re] unfolding c12 by (simp add: im power2_eq_square)
  have B: "pauli_vector Z' \<bullet> pauli_vector Z' = (Re (Z' $ 2 $ 1))\<^sup>2 + (Im (Z' $ 2 $ 1))\<^sup>2 + ((Re (Z' $ 1 $ 1) - Re (Z' $ 2 $ 2)) / 2)\<^sup>2"
    by (simp add: inner_vec_def sum_3 v power2_eq_square)
  have H: "((x - y) / 2)\<^sup>2 = ((x + y) / 2)\<^sup>2 - x * y" for x y :: real by (simp add: power2_eq_square field_simps)
  show "pauli_vector Z' \<bullet> pauli_vector Z' = n \<bullet> n"
    unfolding B H r using A by (simp add: power2_eq_square)
qed

lemma quad_form_conjugate:
  fixes g :: "complex ^ 2 ^ 2"
  assumes g: "adj g ** g = mat 1" "g ** adj g = mat 1"
  shows "quad_form (adj g ** Z ** g) (adj g *v \<xi>) = quad_form Z \<xi>" and "norm (adj g *v \<xi>) = norm \<xi>"
proof -
  note G = unitary_2(2)[OF g]
  have e: "(adj g *v \<xi>) $ \<alpha> = cnj (g $ 1 $ \<alpha>) * \<xi> $ 1 + cnj (g $ 2 $ \<alpha>) * \<xi> $ 2" for \<alpha>
    by (simp add: matrix_vector_mult_def adj_def sum_2)
  let ?h = "\<lambda>\<alpha> \<beta>. g $ \<alpha> $ 1 * cnj (g $ \<beta> $ 1) + g $ \<alpha> $ 2 * cnj (g $ \<beta> $ 2)"
  have "quad_form (adj g ** Z ** g) (adj g *v \<xi>)
      = (\<Sum>\<alpha>\<in>UNIV. \<Sum>\<beta>\<in>UNIV. (\<Sum>\<gamma>\<in>UNIV. \<Sum>\<gamma>'\<in>UNIV. cnj (\<xi> $ \<gamma>) * ?h \<gamma> \<alpha> * Z $ \<alpha> $ \<beta> * ?h \<beta> \<gamma>' * \<xi> $ \<gamma>'))"
    unfolding quad_form_def conjugate_entries e sum_2 complex_cnj_add complex_cnj_mult complex_cnj_cnj complex_cnj_zero by algebra
  also have "\<dots> = quad_form Z \<xi>" unfolding G quad_form_def by (simp add: sum_2)
  finally show "quad_form (adj g ** Z ** g) (adj g *v \<xi>) = quad_form Z \<xi>" .
  have n: "complex_of_real ((norm w)\<^sup>2) = cnj (w $ 1) * w $ 1 + cnj (w $ 2) * w $ 2" for w :: "complex ^ 2"
    unfolding norm_vec_def L2_set_def by (simp add: sum_2 complex_norm_square[symmetric] mult.commute[of "cnj _"])
  have "complex_of_real ((norm (adj g *v \<xi>))\<^sup>2) = cnj (\<xi> $ 1) * \<xi> $ 1 * ?h 1 1 + cnj (\<xi> $ 1) * \<xi> $ 2 * ?h 1 2 + cnj (\<xi> $ 2) * \<xi> $ 1 * ?h 2 1 + cnj (\<xi> $ 2) * \<xi> $ 2 * ?h 2 2"
    unfolding n e complex_cnj_add complex_cnj_mult complex_cnj_cnj by algebra
  also have "\<dots> = complex_of_real ((norm \<xi>)\<^sup>2)" unfolding G n by simp
  finally have "(norm (adj g *v \<xi>))\<^sup>2 = (norm \<xi>)\<^sup>2" unfolding of_real_eq_iff .
  thus "norm (adj g *v \<xi>) = norm \<xi>" by simp
qed

theorem plane_data_change:
  fixes V :: "'k::finite \<Rightarrow> complex ^ 2 ^ 'd::finite"
  assumes D: "plane_data V e s n" and g: "adj g ** g = mat 1" "g ** adj g = mat 1" and c: "\<And>k. cmod (c k) = 1"
  defines "e' \<equiv> \<lambda>j k. cnj (c j) * c k * e j k" and "n' \<equiv> \<lambda>j k. pauli_vector (adj g ** pauli_mat (s j k) (n j k) ** g)"
  shows "plane_data (change_basis V c g) e' s n'"
    and "vector_condition \<tau> \<xi> \<eta> s n \<Longrightarrow> vector_condition \<tau> (adj g *v \<xi>) (adj g *v \<eta>) s n'"
    and "\<And>j k. pauli_mat (s j k) (n' j k) = adj g ** pauli_mat (s j k) (n j k) ** g"
proof -
  note C = conjugate_pauli[OF g]
  show M: "pauli_mat (s j k) (n' j k) = adj g ** pauli_mat (s j k) (n j k) ** g" for j k
    unfolding n'_def by (rule C(1)[symmetric])
  show "plane_data (change_basis V c g) e' s n'"
    unfolding plane_data_def
  proof (intro allI impI conjI)
    fix j k :: 'k assume jk: "j \<noteq> k"
    note P = plane_dataD[OF D jk]
    show "cmod (e' j k) = 1" by (simp add: e'_def norm_mult c P(1))
    show "e' k j = cnj (e' j k)" by (simp add: e'_def P(2) mult_ac)
    show "s k j = s j k" by (rule P(3))
    show "n' k j = n' j k" by (simp add: n'_def P(3,4))
    show "n' j k \<bullet> n' j k = 1 / 3 + (s j k)\<^sup>2 / 9" unfolding n'_def C(2) by (rule P(5))
    show "(adj (change_basis V c g j) ** change_basis V c g k) $ \<alpha> $ \<beta> = e' j k * pauli_mat (s j k) (n' j k) $ \<alpha> $ \<beta>" for \<alpha> \<beta>
      unfolding change_basis_product P(6) M conjugate_entries e'_def sum_2 by algebra
  qed
  show "vector_condition \<tau> (adj g *v \<xi>) (adj g *v \<eta>) s n'" if "vector_condition \<tau> \<xi> \<eta> s n"
    using that unfolding vector_condition_def M quad_form_conjugate(1)[OF g] .
qed

subsection \<open>The normal form for two planes that meet\<close>

lemma eigenvector_basis:
  assumes "Z = pauli_mat 1 n" and "n \<bullet> n = 1 / 3 + 1 / 9"
  shows "\<exists>g :: complex ^ 2 ^ 2. adj g ** g = mat 1 \<and> g ** adj g = mat 1 \<and> pauli_vector (adj g ** Z ** g) = vector [0, 0, 2 / 3]"
proof -
  define a c b where "a = 1 / 3 + n $ 3" and "c = 1 / 3 - n $ 3" and "b = Complex (n $ 1) (n $ 2)"
  have Z: "Z $ 1 $ 1 = of_real a" "Z $ 2 $ 2 = of_real c" "Z $ 2 $ 1 = b" "Z $ 1 $ 2 = cnj b"
    unfolding assms(1) pauli_mat_entries a_def b_def c_def by (simp_all add: complex_eq_iff)
  have nn: "(n $ 1)\<^sup>2 + (n $ 2)\<^sup>2 + (n $ 3)\<^sup>2 = 4 / 9" using assms(2) by (simp add: inner_vec_def sum_3 power2_eq_square)
  have ac: "a + c = 2 / 3" by (simp add: a_def c_def)
  have "(cmod b)\<^sup>2 = (a - 1) * (c - 1)" unfolding b_def cmod_power2 complex.sel a_def c_def using nn by (simp add: power2_eq_square algebra_simps)
  hence bb: "b * cnj b = of_real ((a - 1) * (c - 1))" by (simp only: complex_norm_square[symmetric])
  obtain x y where xy: "x * cnj x + y * cnj y = 1" and k1: "of_real a * x + cnj b * y = x" and k2: "b * x + of_real c * y = y"
  proof (cases "a = 1")
    case True
    hence "b = 0" using bb by simp
    thus ?thesis using that[of 1 0] True by simp
  next
    case False
    define N where "N = (a - 1) * (c - 1) + (a - 1)\<^sup>2"
    have "N = (a - 1) * (a + c - 2)" by (simp add: N_def power2_eq_square algebra_simps)
    hence N: "N = (1 - a) * (4 / 3)" unfolding ac by (simp add: field_simps)
    have "0 \<le> (a - 1) * (c - 1)" using \<open>(cmod b)\<^sup>2 = (a - 1) * (c - 1)\<close> by (metis zero_le_power2)
    moreover have "0 < (a - 1)\<^sup>2" using False by simp
    ultimately have N0: "0 < N" unfolding N_def by linarith
    define r where "r = complex_of_real (1 / sqrt N)"
    have rr: "r * r * of_real N = 1" "cnj r = r"
      using N0 by (simp_all add: r_def of_real_mult[symmetric] del: of_real_mult)
    show ?thesis
    proof (rule that[of "- cnj b * r" "of_real (a - 1) * r"])
      have "(- cnj b * r) * cnj (- cnj b * r) + of_real (a - 1) * r * cnj (of_real (a - 1) * r) = r * r * (b * cnj b + of_real ((a - 1)\<^sup>2))"
        by (simp add: rr(2) power2_eq_square algebra_simps)
      also have "\<dots> = r * r * of_real N" unfolding bb N_def of_real_add ..
      finally show "(- cnj b * r) * cnj (- cnj b * r) + of_real (a - 1) * r * cnj (of_real (a - 1) * r) = 1" unfolding rr(1) .
      show "of_real a * (- cnj b * r) + cnj b * (of_real (a - 1) * r) = - cnj b * r" by (simp add: algebra_simps)
      have "b * (- cnj b * r) + of_real c * (of_real (a - 1) * r) = (of_real c * of_real (a - 1) - b * cnj b) * r" by (simp add: algebra_simps)
      thus "b * (- cnj b * r) + of_real c * (of_real (a - 1) * r) = of_real (a - 1) * r" unfolding bb by (simp add: algebra_simps)
    qed
  qed
  define g :: "complex ^ 2 ^ 2" where "g = (\<chi> i j. if j = 1 then (if i = 1 then x else y) else (if i = 1 then - cnj y else cnj x))"
  have ge: "g $ 1 $ 1 = x" "g $ 2 $ 1 = y" "g $ 1 $ 2 = - cnj y" "g $ 2 $ 2 = cnj x" by (simp_all add: g_def)
  have xy': "cnj x * x + cnj y * y = 1" "y * cnj y + x * cnj x = 1" using xy by (simp_all add: mult_ac add_ac)
  have g: "adj g ** g = mat 1"
    unfolding matrix_eq_2 mult_entry_2 adj_def vec_lambda_beta ge using xy xy' by (simp add: mat_def mult_ac)
  have g': "g ** adj g = mat 1"
    unfolding matrix_eq_2 mult_entry_2 adj_def vec_lambda_beta ge using xy xy' by (simp add: mat_def mult_ac)
  let ?W = "adj g ** Z ** g"
  have W11: "?W $ 1 $ 1 = 1"
  proof -
    have "?W $ 1 $ 1 = cnj x * (of_real a * x + cnj b * y) + cnj y * (b * x + of_real c * y)"
      unfolding conjugate_entries sum_2 ge Z by algebra
    thus ?thesis unfolding k1 k2 xy' .
  qed
  have W21: "?W $ 2 $ 1 = 0"
  proof -
    have "?W $ 2 $ 1 = - y * (of_real a * x + cnj b * y) + x * (b * x + of_real c * y)"
      unfolding conjugate_entries sum_2 ge Z complex_cnj_minus complex_cnj_cnj by algebra
    thus ?thesis unfolding k1 k2 by simp
  qed
  have "Re (?W $ 1 $ 1) + Re (?W $ 2 $ 2) = 2 / 3"
  proof -
    have "?W = pauli_mat 1 (pauli_vector ?W)" unfolding assms(1) by (rule conjugate_pauli(1)[OF g g'])
    hence "?W $ 1 $ 1 + ?W $ 2 $ 2 = pauli_mat 1 (pauli_vector ?W) $ 1 $ 1 + pauli_mat 1 (pauli_vector ?W) $ 2 $ 2" by simp
    also have "\<dots> = 2 / 3" unfolding pauli_mat_entries by (simp add: complex_eq_iff)
    finally show ?thesis by (metis Re_divide_numeral complex_Re_numeral plus_complex.simps(1))
  qed
  hence "Re (?W $ 2 $ 2) = - 1 / 3" using W11 by simp
  hence "pauli_vector ?W = vector [0, 0, 2 / 3]"
    unfolding pauli_vector_def W21 minus_complex.simps W11 by simp
  thus ?thesis using g g' by blast
qed

lemma pauli_mat_uminus: "pauli_mat (- s) (- n) $ \<alpha> $ \<beta> = - (pauli_mat s n $ \<alpha> $ \<beta>)"
  using exhaust_2[of \<alpha>] exhaust_2[of \<beta>] by (elim disjE) (simp_all add: pauli_mat_entries complex_eq_iff)

lemma plane_data_uminus:
  assumes "plane_data V e s n"
  shows "plane_data V (\<lambda>j k. - e j k) (\<lambda>j k. - s j k) (\<lambda>j k. - n j k)"
    and "vector_condition \<tau> \<xi> \<eta> s n \<Longrightarrow> vector_condition \<tau> \<xi> \<eta> (\<lambda>j k. - s j k) (\<lambda>j k. - n j k)"
proof -
  show "plane_data V (\<lambda>j k. - e j k) (\<lambda>j k. - s j k) (\<lambda>j k. - n j k)"
    unfolding plane_data_def pauli_mat_uminus
  proof (intro allI impI conjI)
    fix j k :: 'a assume "j \<noteq> k"
    note P = plane_dataD[OF assms this]
    show "cmod (- e j k) = 1" using P(1) by simp
    show "- e k j = cnj (- e j k)" unfolding P(2) by simp
    show "- s k j = - s j k" "- n k j = - n j k" unfolding P(3,4) by (rule refl)+
    show "- n j k \<bullet> - n j k = 1 / 3 + (- s j k)\<^sup>2 / 9" using P(5) by simp
    show "(adj (V j) ** V k) $ \<alpha> $ \<beta> = - e j k * - pauli_mat (s j k) (n j k) $ \<alpha> $ \<beta>" for \<alpha> \<beta>
      unfolding P(6) by simp
  qed
  have "quad_form (pauli_mat (- a) (- b)) z = - quad_form (pauli_mat a b) z" for a b z
    unfolding quad_form_def pauli_mat_uminus by (simp add: sum_negf)
  thus "vector_condition \<tau> \<xi> \<eta> s n \<Longrightarrow> vector_condition \<tau> \<xi> \<eta> (\<lambda>j k. - s j k) (\<lambda>j k. - n j k)"
    unfolding vector_condition_def by simp
qed

theorem meeting_normal_form:
  fixes V :: "'k::finite \<Rightarrow> complex ^ 2 ^ 'd::finite"
  assumes F: "plane_frame V" and D: "plane_data V e s n" and T: "vector_condition \<tau> \<xi> \<eta> s n"
    and nx: "norm \<xi> = 1" and ny: "norm \<eta> = 1" and ij: "i \<noteq> j" and s1: "\<bar>s i j\<bar> = 1"
  shows "\<exists>(W :: 'k \<Rightarrow> complex ^ 2 ^ 'd) e' s' n' \<xi>' \<eta>'. plane_frame W \<and> plane_data W e' s' n' \<and> vector_condition \<tau> \<xi>' \<eta>' s' n' \<and>
    norm \<xi>' = 1 \<and> norm \<eta>' = 1 \<and> s' i j = 1 \<and> n' i j = vector [0, 0, 2 / 3] \<and> (\<forall>l. l \<noteq> i \<longrightarrow> e' i l = 1)"
proof -
  have main: ?thesis if D: "plane_data V e s n" and T: "vector_condition \<tau> \<xi> \<eta> s n" and s: "s i j = 1" for e s n
  proof -
    have "n i j \<bullet> n i j = 1 / 3 + 1 / 9" using plane_dataD(5)[OF D ij] unfolding s by simp
    then obtain g :: "complex ^ 2 ^ 2" where g: "adj g ** g = mat 1" "g ** adj g = mat 1"
      and v: "pauli_vector (adj g ** pauli_mat 1 (n i j) ** g) = vector [0, 0, 2 / 3]"
      using eigenvector_basis[OF refl] by blast
    define c where "c l = (if l = i then 1 else cnj (e i l))" for l
    have c: "cmod (c l) = 1" for l using plane_dataD(1)[OF D, of i l] by (auto simp: c_def)
    have cc: "c l * cnj (c l) = 1" for l using c[of l] by (simp only: complex_norm_square[symmetric]) simp
    note P = plane_data_change[OF D g c]
    show ?thesis
    proof (intro exI conjI)
      show "plane_frame (change_basis V c g)" by (rule plane_frame_change[OF F g cc])
      show "plane_data (change_basis V c g) (\<lambda>j k. cnj (c j) * c k * e j k) s (\<lambda>j k. pauli_vector (adj g ** pauli_mat (s j k) (n j k) ** g))"
        by (rule P(1))
      show "vector_condition \<tau> (adj g *v \<xi>) (adj g *v \<eta>) s (\<lambda>j k. pauli_vector (adj g ** pauli_mat (s j k) (n j k) ** g))"
        by (rule P(2)[OF T])
      show "norm (adj g *v \<xi>) = 1" unfolding quad_form_conjugate(2)[OF g] by (rule nx)
      show "norm (adj g *v \<eta>) = 1" unfolding quad_form_conjugate(2)[OF g] by (rule ny)
      show "s i j = 1" by (rule s)
      show "pauli_vector (adj g ** pauli_mat (s i j) (n i j) ** g) = vector [0, 0, 2 / 3]" unfolding s by (rule v)
      show "\<forall>l. l \<noteq> i \<longrightarrow> cnj (c i) * c l * e i l = 1"
        using phase_square[OF D, of i] by (simp add: c_def mult.commute)
    qed
  qed
  show ?thesis
  proof (cases "s i j = 1")
    case True
    show ?thesis by (rule main[OF D T True])
  next
    case False
    hence "- s i j = 1" using s1 by linarith
    thus ?thesis by (rule main[OF plane_data_uminus(1)[OF D] plane_data_uminus(2)[OF D T]])
  qed
qed

definition meeting_planes :: "('k::finite \<Rightarrow> complex ^ 2 ^ 'd::finite) \<Rightarrow> ('k \<Rightarrow> 'k \<Rightarrow> complex) \<Rightarrow> ('k \<Rightarrow> 'k \<Rightarrow> real) \<Rightarrow> ('k \<Rightarrow> 'k \<Rightarrow> real ^ 3) \<Rightarrow> 'k \<Rightarrow> 'k \<Rightarrow> bool" where
  "meeting_planes V e s n i j \<longleftrightarrow> plane_frame V \<and> plane_data V e s n \<and> CARD('d) = 4 \<and> CARD('k) = 16 \<and>
     i \<noteq> j \<and> s i j = 1 \<and> n i j = vector [0, 0, 2 / 3] \<and> (\<forall>l. l \<noteq> i \<longrightarrow> e i l = 1)"

end
