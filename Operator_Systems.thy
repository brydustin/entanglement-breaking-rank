theory Operator_Systems
  imports Complex_Matrix_Spaces
begin

section \<open>Channels and their operator systems\<close>

text \<open>A channel is given by a finite family of Kraus operators $A_i$ with $\sum_iA_i^*A_i=I$.  Its operator system is the
span of the products $A_i^*A_j$.\<close>

definition kraus_map :: "('k::finite \<Rightarrow> complex ^ 'd::finite ^ 'r::finite) \<Rightarrow> complex ^ 'd ^ 'd \<Rightarrow> complex ^ 'r ^ 'r" where
  "kraus_map A X = (\<Sum>i\<in>UNIV. A i ** X ** adj (A i))"

definition dual_map :: "('k::finite \<Rightarrow> complex ^ 'd::finite ^ 'r::finite) \<Rightarrow> complex ^ 'r ^ 'r \<Rightarrow> complex ^ 'd ^ 'd" where
  "dual_map A Y = (\<Sum>i\<in>UNIV. adj (A i) ** Y ** A i)"

definition channel :: "('k::finite \<Rightarrow> complex ^ 'd::finite ^ 'r::finite) \<Rightarrow> bool" where
  "channel A \<longleftrightarrow> (\<Sum>i\<in>UNIV. adj (A i) ** A i) = mat 1"

definition products :: "('k::finite \<Rightarrow> complex ^ 'd::finite ^ 'r::finite) \<Rightarrow> 'k \<times> 'k \<Rightarrow> complex ^ 'd ^ 'd" where
  "products A p = adj (A (fst p)) ** A (snd p)"

definition operator_system :: "('k::finite \<Rightarrow> complex ^ 'd::finite ^ 'r::finite) \<Rightarrow> (complex ^ 'd ^ 'd) set" where
  "operator_system A = mspace.span (range (products A))"

lemma subspace_operator_system: "mspace.subspace (operator_system A)"
  unfolding operator_system_def by (rule mspace.subspace_span)

lemma matrix_sum_mult: "(\<Sum>i\<in>I. F i) ** B = (\<Sum>i\<in>I. F i ** B)" "C ** (\<Sum>i\<in>I. F i) = (\<Sum>i\<in>I. C ** F i)"
  for F :: "'i \<Rightarrow> complex ^ 'm::finite ^ 'n::finite" and B :: "complex ^ 'l ^ 'm" and C :: "complex ^ 'n ^ 'l"
proof -
  show "(\<Sum>i\<in>I. F i) ** B = (\<Sum>i\<in>I. F i ** B)"
    unfolding matrix_matrix_mult_def vec_eq_iff by (simp add: sum_distrib_right) (intro allI sum.swap)
  show "C ** (\<Sum>i\<in>I. F i) = (\<Sum>i\<in>I. C ** F i)"
    unfolding matrix_matrix_mult_def vec_eq_iff by (simp add: sum_distrib_left) (intro allI sum.swap)
qed

text \<open>The Kraus operators of $\Phi^*\circ\Phi$ are the products $A_i^*A_j$.\<close>

lemma dual_kraus_composition: "dual_map A (kraus_map A X) = kraus_map (products A) X"
proof -
  have "adj (A i) ** (A j ** X ** adj (A j)) ** A i = products A (i, j) ** X ** adj (products A (i, j))" for i j
    by (simp add: products_def adj_mult matrix_mul_assoc)
  hence "dual_map A (kraus_map A X) = (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. products A (i, j) ** X ** adj (products A (i, j)))"
    unfolding dual_map_def kraus_map_def matrix_sum_mult by simp
  thus ?thesis unfolding kraus_map_def by (simp add: sum.cartesian_product flip: UNIV_Times_UNIV)
qed

subsection \<open>The Choi matrix\<close>

text \<open>The Choi matrix of a linear map $\Psi$ on $M_d$ acts on $M_d=\mathbb C^d\otimes\mathbb C^d$.\<close>

definition choi_operator :: "(complex ^ 'd::finite ^ 'd \<Rightarrow> complex ^ 'd ^ 'd) \<Rightarrow> complex ^ 'd ^ 'd \<Rightarrow> complex ^ 'd ^ 'd" where
  "choi_operator \<Psi> Z = (\<chi> i j. \<Sum>k\<in>UNIV. \<Sum>l\<in>UNIV. \<Psi> (unit_matrix (j, l)) $ i $ k * Z $ k $ l)"

definition choi_rank :: "(complex ^ 'd::finite ^ 'd \<Rightarrow> complex ^ 'd ^ 'd) \<Rightarrow> nat" where
  "choi_rank \<Psi> = mspace.dim (range (choi_operator \<Psi>))"

definition completely_positive_le :: "(complex ^ 'd::finite ^ 'd \<Rightarrow> complex ^ 'd ^ 'd) \<Rightarrow> (complex ^ 'd ^ 'd \<Rightarrow> complex ^ 'd ^ 'd) \<Rightarrow> bool" where
  "completely_positive_le \<Psi> \<Theta> \<longleftrightarrow> (\<forall>Z. \<exists>r\<ge>0. hs Z (choi_operator \<Theta> Z) - hs Z (choi_operator \<Psi> Z) = of_real r)"

lemma kraus_map_unit: "kraus_map B (unit_matrix (j, l)) $ i $ k = (\<Sum>m\<in>UNIV. B m $ i $ j * cnj (B m $ k $ l))"
proof -
  have "(B m ** unit_matrix (j, l) ** adj (B m)) $ i $ k = B m $ i $ j * cnj (B m $ k $ l)" for m
  proof -
    have "(B m ** unit_matrix (j, l) ** adj (B m)) $ i $ k = (\<Sum>b\<in>UNIV. \<Sum>a\<in>UNIV. if a = j then (if b = l then B m $ i $ a * cnj (B m $ k $ b) else 0) else 0)"
      unfolding matrix_matrix_mult_def adj_def vec_lambda_beta sum_distrib_right by (intro sum.cong refl) simp
    thus ?thesis by simp
  qed
  thus ?thesis unfolding kraus_map_def by simp
qed

lemma choi_operator_kraus: "choi_operator (kraus_map B) Z = (\<Sum>m\<in>UNIV. mscale (hs (B m) Z) (B m))"
  for B :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd"
proof -
  have "choi_operator (kraus_map B) Z $ i $ j = (\<Sum>m\<in>UNIV. mscale (hs (B m) Z) (B m)) $ i $ j" for i j
  proof -
    have "choi_operator (kraus_map B) Z $ i $ j = (\<Sum>k\<in>UNIV. \<Sum>l\<in>UNIV. \<Sum>m\<in>UNIV. B m $ i $ j * (cnj (B m $ k $ l) * Z $ k $ l))"
      unfolding choi_operator_def vec_lambda_beta kraus_map_unit sum_distrib_right by (simp only: mult.assoc)
    also have "\<dots> = (\<Sum>m\<in>UNIV. \<Sum>k\<in>UNIV. \<Sum>l\<in>UNIV. B m $ i $ j * (cnj (B m $ k $ l) * Z $ k $ l))"
      by (rule sum_rotate[symmetric])
    also have "\<dots> = (\<Sum>m\<in>UNIV. hs (B m) Z * B m $ i $ j)" unfolding hs_def sum_distrib_right by (simp only: mult_ac)
    finally show ?thesis by simp
  qed
  thus ?thesis by (simp add: vec_eq_iff)
qed

lemma hs_sum_right: "hs A (\<Sum>m\<in>M. F m) = (\<Sum>m\<in>M. hs A (F m))" for A :: "complex ^ 'd::finite ^ 'd"
proof (induction M rule: infinite_finite_induct)
  case (insert m M) thus ?case by (simp add: hs_plus)
qed simp_all

lemma choi_form_kraus: "hs Z (choi_operator (kraus_map B) Z) = of_real (\<Sum>m\<in>UNIV. (cmod (hs (B m) Z))\<^sup>2)"
  for B :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd"
proof -
  have "hs (B m) Z * hs Z (B m) = of_real ((cmod (hs (B m) Z))\<^sup>2)" for m
    unfolding complex_norm_square using hs_commute[of Z "B m"] by simp
  thus ?thesis unfolding choi_operator_kraus hs_sum_right hs_mscale by simp
qed

lemma choi_form_zero_iff: "(\<Sum>m\<in>UNIV. (cmod (hs (B m) Z))\<^sup>2) = 0 \<longleftrightarrow> Z \<in> perp (mspace.span (range B))"
  for B :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd"
  unfolding perp_span unfolding perp_def by (subst sum_nonneg_eq_0_iff) auto

lemma range_choi_operator: "range (choi_operator (kraus_map B)) = mspace.span (range B)"
  for B :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd"
proof -
  let ?R = "range (choi_operator (kraus_map B))"
  have add: "choi_operator (kraus_map B) (Y + Z) = choi_operator (kraus_map B) Y + choi_operator (kraus_map B) Z" for Y Z
    by (simp add: choi_operator_def vec_eq_iff distrib_left sum.distrib)
  have sc: "choi_operator (kraus_map B) (mscale c Z) = mscale c (choi_operator (kraus_map B) Z)" for c Z
    by (simp add: choi_operator_def vec_eq_iff sum_distrib_left mult_ac)
  have sub: "mspace.subspace ?R"
    unfolding mspace.subspace_def
  proof (intro conjI ballI allI)
    have "choi_operator (kraus_map B) 0 = 0" by (simp add: choi_operator_def vec_eq_iff)
    thus "0 \<in> ?R" by (metis rangeI)
    fix Y Z assume "Y \<in> ?R" "Z \<in> ?R"
    then obtain Y' Z' where "Y = choi_operator (kraus_map B) Y'" "Z = choi_operator (kraus_map B) Z'" by blast
    thus "Y + Z \<in> ?R" by (simp only: add[symmetric] rangeI)
  next
    fix c Y assume "Y \<in> ?R"
    then obtain Y' where "Y = choi_operator (kraus_map B) Y'" by blast
    thus "mscale c Y \<in> ?R" by (simp only: sc[symmetric] rangeI)
  qed
  have "perp ?R = perp (mspace.span (range B))"
  proof
    show "perp ?R \<subseteq> perp (mspace.span (range B))"
    proof
      fix Z assume "Z \<in> perp ?R"
      hence "hs (choi_operator (kraus_map B) Z) Z = 0" by (simp add: perp_def)
      hence "hs Z (choi_operator (kraus_map B) Z) = 0" using hs_commute[of Z "choi_operator (kraus_map B) Z"] by simp
      thus "Z \<in> perp (mspace.span (range B))" unfolding choi_form_kraus of_real_eq_0_iff choi_form_zero_iff .
    qed
    have "choi_operator (kraus_map B) Z \<in> mspace.span (range B)" for Z
      unfolding choi_operator_kraus by (rule mspace.span_sum, rule mspace.span_scale, rule mspace.span_base, rule rangeI)
    hence "?R \<subseteq> mspace.span (range B)" by blast
    thus "perp (mspace.span (range B)) \<subseteq> perp ?R" unfolding perp_def by blast
  qed
  thus ?thesis using perp_eq_iff[OF sub mspace.subspace_span] by blast
qed

lemma choi_rank_kraus: "choi_rank (kraus_map B) = mspace.dim (mspace.span (range B))" for B :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd"
  unfolding choi_rank_def range_choi_operator ..

corollary dim_operator_system: "mspace.dim (operator_system A) = choi_rank (dual_map A \<circ> kraus_map A)"
proof -
  have "dual_map A \<circ> kraus_map A = kraus_map (products A)" by (rule ext) (simp add: dual_kraus_composition)
  thus ?thesis by (simp only: choi_rank_kraus operator_system_def)
qed

subsection \<open>Equal operator systems and domination\<close>

lemma span_range_coefficients:
  fixes B :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd"
  assumes "M \<in> mspace.span (range B)"
  shows "\<exists>c. M = (\<Sum>m\<in>UNIV. mscale (c m) (B m))"
  using assms
proof (induction rule: mspace.span_induct_alt)
  case base
  show ?case by (rule exI[of _ "\<lambda>m. 0"]) (simp add: vec_eq_iff)
next
  case (step a x y)
  then obtain k c where k: "x = B k" and c: "y = (\<Sum>m\<in>UNIV. mscale (c m) (B m))" by blast
  have "mscale a x + y = (\<Sum>m\<in>UNIV. mscale ((if m = k then a else 0) + c m) (B m))"
  proof -
    have "mscale ((if m = k then a else 0) + c m) (B m) = (if m = k then mscale a (B m) else 0) + mscale (c m) (B m)" for m
      by (simp add: vec_eq_iff algebra_simps)
    thus ?thesis by (simp add: sum.distrib k c)
  qed
  thus ?case by (rule exI[of _ "\<lambda>m. (if m = k then a else 0) + c m"])
qed

lemma span_le_iff_dominated:
  fixes B :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd" and C :: "'l::finite \<Rightarrow> complex ^ 'd ^ 'd"
  shows "mspace.span (range B) \<subseteq> mspace.span (range C) \<longleftrightarrow> (\<exists>c>0. \<forall>Z. (\<Sum>m\<in>UNIV. (cmod (hs (B m) Z))\<^sup>2) \<le> c * (\<Sum>m\<in>UNIV. (cmod (hs (C m) Z))\<^sup>2))"
proof
  assume "mspace.span (range B) \<subseteq> mspace.span (range C)"
  hence "B m \<in> mspace.span (range C)" for m using mspace.span_base[of "B m" "range B"] by blast
  hence "\<exists>c. B m = (\<Sum>n\<in>UNIV. mscale (c n) (C n))" for m by (rule span_range_coefficients)
  then obtain c where c: "\<And>m. B m = (\<Sum>n\<in>UNIV. mscale (c m n) (C n))" by metis
  define K where "K = 1 + (\<Sum>m\<in>UNIV. \<Sum>n\<in>UNIV. (cmod (c m n))\<^sup>2)"
  have K: "K > 0" unfolding K_def by (intro add_pos_nonneg sum_nonneg) simp_all
  have "(\<Sum>m\<in>UNIV. (cmod (hs (B m) Z))\<^sup>2) \<le> K * (\<Sum>n\<in>UNIV. (cmod (hs (C n) Z))\<^sup>2)" for Z
  proof -
    let ?S = "\<Sum>n\<in>UNIV. (cmod (hs (C n) Z))\<^sup>2"
    have "(cmod (hs (B m) Z))\<^sup>2 \<le> (\<Sum>n\<in>UNIV. (cmod (c m n))\<^sup>2) * ?S" for m
    proof -
      have "hs Z (B m) = (\<Sum>n\<in>UNIV. c m n * hs Z (C n))" unfolding c[of m] hs_sum_right hs_mscale ..
      moreover have n: "cmod (hs Y Z) = cmod (hs Z Y)" for Y by (subst hs_commute) simp
      ultimately have "cmod (hs (B m) Z) \<le> (\<Sum>n\<in>UNIV. cmod (c m n) * cmod (hs (C n) Z))"
        using norm_sum[of "\<lambda>n. c m n * hs Z (C n)" UNIV] by (simp add: norm_mult)
      hence "(cmod (hs (B m) Z))\<^sup>2 \<le> (\<Sum>n\<in>UNIV. cmod (c m n) * cmod (hs (C n) Z))\<^sup>2" by (intro power_mono) simp_all
      also have "\<dots> \<le> (\<Sum>n\<in>UNIV. (cmod (c m n))\<^sup>2) * ?S" by (rule Cauchy_Schwarz_ineq_sum)
      finally show ?thesis .
    qed
    hence "(\<Sum>m\<in>UNIV. (cmod (hs (B m) Z))\<^sup>2) \<le> (\<Sum>m\<in>UNIV. (\<Sum>n\<in>UNIV. (cmod (c m n))\<^sup>2) * ?S)" by (intro sum_mono)
    also have "\<dots> = (\<Sum>m\<in>UNIV. \<Sum>n\<in>UNIV. (cmod (c m n))\<^sup>2) * ?S" by (rule sum_distrib_right[symmetric])
    also have "\<dots> \<le> K * ?S" unfolding K_def by (intro mult_right_mono sum_nonneg) simp_all
    finally show ?thesis .
  qed
  thus "\<exists>c>0. \<forall>Z. (\<Sum>m\<in>UNIV. (cmod (hs (B m) Z))\<^sup>2) \<le> c * (\<Sum>m\<in>UNIV. (cmod (hs (C m) Z))\<^sup>2)" using K by blast
next
  assume "\<exists>c>0. \<forall>Z. (\<Sum>m\<in>UNIV. (cmod (hs (B m) Z))\<^sup>2) \<le> c * (\<Sum>m\<in>UNIV. (cmod (hs (C m) Z))\<^sup>2)"
  then obtain c where c: "\<And>Z. (\<Sum>m\<in>UNIV. (cmod (hs (B m) Z))\<^sup>2) \<le> c * (\<Sum>m\<in>UNIV. (cmod (hs (C m) Z))\<^sup>2)" by blast
  have "Z \<in> perp (mspace.span (range B))" if "Z \<in> perp (mspace.span (range C))" for Z
  proof -
    have "(\<Sum>m\<in>UNIV. (cmod (hs (B m) Z))\<^sup>2) \<le> 0" using c[of Z] that unfolding choi_form_zero_iff[symmetric] by simp
    hence "(\<Sum>m\<in>UNIV. (cmod (hs (B m) Z))\<^sup>2) = 0" by (intro antisym sum_nonneg) simp_all
    thus ?thesis unfolding choi_form_zero_iff .
  qed
  thus "mspace.span (range B) \<subseteq> mspace.span (range C)" using perp_antimono_iff[OF mspace.subspace_span mspace.subspace_span] by blast
qed

end
