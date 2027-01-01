theory Same_Operator_System
  imports Operator_Systems
begin

section \<open>Channels with the same operator system\<close>

text \<open>The complement $\Phi^c(X)=[\mathrm{Tr}(A_iXA_j^*)]_{ij}$.\<close>

definition complement_map :: "('k::finite \<Rightarrow> complex ^ 'd::finite ^ 'r::finite) \<Rightarrow> complex ^ 'd ^ 'd \<Rightarrow> complex ^ 'k ^ 'k" where
  "complement_map A X = (\<chi> i j. trace (A i ** X ** adj (A j)))"

text \<open>The output of the vector $\xi\in\mathbb C^k\otimes\mathbb C^d$ with matrix $X$ under $\mathrm{id}\otimes\Phi$.\<close>

definition output_vector :: "complex ^ 'd::finite ^ 'r::finite \<Rightarrow> complex ^ 'k::finite ^ 'd \<Rightarrow> complex ^ ('k \<times> 'r)" where
  "output_vector M X = (\<chi> p. (M ** X) $ snd p $ fst p)"

definition ampliated_output :: "('n::finite \<Rightarrow> complex ^ 'd::finite ^ 'r::finite) \<Rightarrow> complex ^ 'k::finite ^ 'd \<Rightarrow> complex ^ ('k \<times> 'r) ^ ('k \<times> 'r)" where
  "ampliated_output A X = (\<Sum>i\<in>UNIV. outer (output_vector (A i) X) (output_vector (A i) X))"

lemma trace_cyclic: "trace (M ** N) = trace (N ** M)" for M :: "complex ^ 'm::finite ^ 'n::finite" and N :: "complex ^ 'n ^ 'm"
  unfolding trace_def matrix_matrix_mult_def by (simp add: mult.commute) (rule sum.swap)

lemma trace_mult_hs: "trace (M ** N) = hs (adj M) N" for M N :: "complex ^ 'd::finite ^ 'd"
  unfolding trace_def hs_def matrix_matrix_mult_def adj_def by (simp, rule sum.swap)

lemma complement_entry: "complement_map A X $ i $ j = hs (products A (i, j)) X"
proof -
  have "trace (A i ** X ** adj (A j)) = trace (adj (A j) ** (A i ** X))" by (rule trace_cyclic)
  also have "\<dots> = trace ((adj (A j) ** A i) ** X)" by (simp only: matrix_mul_assoc)
  also have "\<dots> = hs (products A (i, j)) X" unfolding trace_mult_hs by (simp add: products_def adj_mult)
  finally show ?thesis by (simp add: complement_map_def)
qed

lemma complement_kernel: "{X. complement_map A X = 0} = perp (operator_system A)"
proof -
  have "complement_map A X = 0 \<longleftrightarrow> (\<forall>p. hs (products A p) X = 0)" for X
    unfolding vec_eq_iff complement_entry by auto
  thus ?thesis unfolding operator_system_def perp_span unfolding perp_def by auto
qed

lemma output_inner:
  fixes M N :: "complex ^ 'd::finite ^ 'r::finite" and X Y :: "complex ^ 'k::finite ^ 'd"
  shows "cinner (output_vector M X) (output_vector N Y) = hs (adj N ** M) (Y ** adj X)"
proof -
  have "cinner (output_vector M X) (output_vector N Y) = (\<Sum>k\<in>UNIV. \<Sum>r\<in>UNIV. cnj ((M ** X) $ r $ k) * (N ** Y) $ r $ k)"
    unfolding cinner_def output_vector_def vec_lambda_beta sum_pair fst_conv snd_conv ..
  also have "\<dots> = trace (adj (M ** X) ** (N ** Y))" by (simp add: trace_def matrix_matrix_mult_def adj_def)
  also have "\<dots> = trace (adj X ** ((adj M ** N) ** Y))" by (simp only: adj_mult matrix_mul_assoc)
  also have "\<dots> = trace (((adj M ** N) ** Y) ** adj X)" by (rule trace_cyclic)
  also have "\<dots> = trace ((adj M ** N) ** (Y ** adj X))" by (simp only: matrix_mul_assoc)
  also have "\<dots> = hs (adj N ** M) (Y ** adj X)" unfolding trace_mult_hs by (simp add: adj_mult)
  finally show ?thesis .
qed

lemma outer_mult_outer: "outer a b ** outer u v = mscale (cinner b u) (outer a v)" for a b u v :: "complex ^ 'n::finite"
  by (simp add: outer_def matrix_matrix_mult_def vec_eq_iff cinner_def sum_distrib_left sum_distrib_right mult_ac)

theorem orthogonal_outputs:
  fixes A :: "'n::finite \<Rightarrow> complex ^ 'd::finite ^ 'r::finite" and X Y :: "complex ^ 'k::finite ^ 'd"
  shows "ampliated_output A X ** ampliated_output A Y = 0 \<longleftrightarrow> Y ** adj X \<in> perp (operator_system A)"
proof -
  let ?u = "\<lambda>i. output_vector (A i) X" and ?v = "\<lambda>j. output_vector (A j) Y"
  have P: "ampliated_output A X ** ampliated_output A Y = (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. mscale (cinner (?u i) (?v j)) (outer (?u i) (?v j)))"
    unfolding ampliated_output_def matrix_sum_mult outer_mult_outer by (rule sum.swap)
  have "ampliated_output A X ** ampliated_output A Y = 0 \<longleftrightarrow> (\<forall>i j. cinner (?u i) (?v j) = 0)"
  proof
    assume z: "ampliated_output A X ** ampliated_output A Y = 0"
    have m: "trace (mscale c (outer a b)) = c * cinner b a" for c and a b :: "complex ^ ('k \<times> 'r)"
      by (simp add: trace_def outer_def cinner_def sum_distrib_left mult_ac)
    have tr: "trace (\<Sum>i\<in>I. F i) = (\<Sum>i\<in>I. trace (F i))" for I and F :: "'n \<Rightarrow> complex ^ ('k \<times> 'r) ^ ('k \<times> 'r)"
      unfolding trace_def sum_matrix_entry by (rule sum.swap)
    have "trace (ampliated_output A X ** ampliated_output A Y) = (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. cinner (?u i) (?v j) * cinner (?v j) (?u i))"
      unfolding P tr m ..
    hence "complex_of_real (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. (cmod (cinner (?u i) (?v j)))\<^sup>2) = 0"
      unfolding z cinner_mult_flip of_real_sum by (simp add: trace_def)
    hence s: "(\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. (cmod (cinner (?u i) (?v j)))\<^sup>2) = 0" by (simp only: of_real_eq_0_iff)
    show "\<forall>i j. cinner (?u i) (?v j) = 0"
    proof (intro allI)
      fix i j
      have "(\<Sum>j\<in>UNIV. (cmod (cinner (?u i) (?v j)))\<^sup>2) = 0" using s by (subst (asm) sum_nonneg_eq_0_iff) (simp_all add: sum_nonneg)
      hence "(cmod (cinner (?u i) (?v j)))\<^sup>2 = 0" by (subst (asm) sum_nonneg_eq_0_iff) simp_all
      thus "cinner (?u i) (?v j) = 0" by simp
    qed
  next
    assume "\<forall>i j. cinner (?u i) (?v j) = 0"
    thus "ampliated_output A X ** ampliated_output A Y = 0" unfolding P by (simp add: vec_eq_iff)
  qed
  also have "\<dots> \<longleftrightarrow> (\<forall>p. hs (products A p) (Y ** adj X) = 0)"
    unfolding output_inner products_def by auto
  also have "\<dots> \<longleftrightarrow> Y ** adj X \<in> perp (operator_system A)" unfolding operator_system_def perp_span unfolding perp_def by auto
  finally show ?thesis .
qed

theorem same_operator_system_iff:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'r::finite" and B :: "'l::finite \<Rightarrow> complex ^ 'd ^ 's::finite"
  defines "\<Psi> \<equiv> dual_map A \<circ> kraus_map A" and "\<Theta> \<equiv> dual_map B \<circ> kraus_map B"
  shows "operator_system A = operator_system B \<longleftrightarrow>
      (\<exists>c>0. completely_positive_le \<Psi> (\<lambda>X. c *\<^sub>R \<Theta> X) \<and> completely_positive_le \<Theta> (\<lambda>X. c *\<^sub>R \<Psi> X))" (is "?S \<longleftrightarrow> ?dom")
    and "operator_system A = operator_system B \<longleftrightarrow> choi_rank \<Psi> = choi_rank (\<lambda>X. \<Psi> X + \<Theta> X) \<and> choi_rank \<Theta> = choi_rank (\<lambda>X. \<Psi> X + \<Theta> X)"
    and "operator_system A = operator_system B \<longleftrightarrow> {X. complement_map A X = 0} = {X. complement_map B X = 0}"
    and "operator_system A = operator_system B \<longleftrightarrow> (\<forall>X Y :: complex ^ 'd ^ 'd. ampliated_output A X ** ampliated_output A Y = 0 \<longleftrightarrow> ampliated_output B X ** ampliated_output B Y = 0)"
proof -
  have P: "\<Psi> = kraus_map (products A)" and T: "\<Theta> = kraus_map (products B)" unfolding \<Psi>_def \<Theta>_def by (simp_all add: fun_eq_iff dual_kraus_composition)
  let ?f = "\<lambda>Z. \<Sum>p\<in>UNIV. (cmod (hs (products A p) Z))\<^sup>2" and ?g = "\<lambda>Z. \<Sum>p\<in>UNIV. (cmod (hs (products B p) Z))\<^sup>2"
  have sc: "choi_operator (\<lambda>X. c *\<^sub>R \<Phi> X) Z = mscale (of_real c) (choi_operator \<Phi> Z)" for c Z and \<Phi> :: "complex ^ 'd ^ 'd \<Rightarrow> complex ^ 'd ^ 'd"
    by (simp add: choi_operator_def vec_eq_iff scaleR_conv_of_real[of _ "_ :: complex"] sum_distrib_left mult_ac)
  have le: "(\<exists>r\<ge>0. complex_of_real u - of_real v = of_real r) \<longleftrightarrow> v \<le> u" for u v
    unfolding of_real_diff[symmetric] of_real_eq_iff by (metis diff_ge_0_iff_ge)
  have L: "completely_positive_le \<Psi> (\<lambda>X. c *\<^sub>R \<Theta> X) \<longleftrightarrow> (\<forall>Z. ?f Z \<le> c * ?g Z)" "completely_positive_le \<Theta> (\<lambda>X. c *\<^sub>R \<Psi> X) \<longleftrightarrow> (\<forall>Z. ?g Z \<le> c * ?f Z)" for c
    unfolding completely_positive_le_def sc hs_mscale P T choi_form_kraus of_real_mult[symmetric] le by (rule refl)+
  have AB: "operator_system A \<subseteq> operator_system B \<longleftrightarrow> (\<exists>c>0. \<forall>Z. ?f Z \<le> c * ?g Z)" and BA: "operator_system B \<subseteq> operator_system A \<longleftrightarrow> (\<exists>c>0. \<forall>Z. ?g Z \<le> c * ?f Z)"
    unfolding operator_system_def by (rule span_le_iff_dominated)+
  have fg: "?f Z \<ge> 0" "?g Z \<ge> 0" for Z by (simp_all add: sum_nonneg)
  show "?S \<longleftrightarrow> ?dom"
  proof
    assume ?S
    then obtain c c' where c: "c > 0" "\<And>Z. ?f Z \<le> c * ?g Z" "c' > 0" "\<And>Z. ?g Z \<le> c' * ?f Z" using AB BA by blast
    have "?f Z \<le> max c c' * ?g Z" "?g Z \<le> max c c' * ?f Z" for Z
      using c(2)[of Z] c(4)[of Z] mult_right_mono[OF max.cobounded1[of c c'] fg(2)[of Z]] mult_right_mono[OF max.cobounded2[of c' c] fg(1)[of Z]] by linarith+
    thus ?dom unfolding L using c(1) by (intro exI[of _ "max c c'"]) simp
  next
    assume ?dom thus ?S unfolding L using AB BA by blast
  qed
  show "?S \<longleftrightarrow> choi_rank \<Psi> = choi_rank (\<lambda>X. \<Psi> X + \<Theta> X) \<and> choi_rank \<Theta> = choi_rank (\<lambda>X. \<Psi> X + \<Theta> X)"
  proof -
    define C where "C m = (case m of Inl p \<Rightarrow> products A p | Inr q \<Rightarrow> products B q)" for m
    have "kraus_map C X = \<Psi> X + \<Theta> X" for X
      unfolding P T kraus_map_def UNIV_Plus_UNIV[symmetric] by (subst sum.Plus) (simp_all add: C_def)
    hence s: "(\<lambda>X. \<Psi> X + \<Theta> X) = kraus_map C" by (simp add: fun_eq_iff)
    have rC: "range C = range (products A) \<union> range (products B)" unfolding UNIV_Plus_UNIV[symmetric] Plus_def image_Un image_image by (simp add: C_def)
    have sub: "operator_system A \<subseteq> mspace.span (range C)" "operator_system B \<subseteq> mspace.span (range C)"
      unfolding operator_system_def rC by (intro mspace.span_mono; blast)+
    have d: "mspace.dim S' = mspace.dim T' \<longleftrightarrow> S' = T'" if "S' \<subseteq> T'" "mspace.subspace S'" "mspace.subspace T'" for S' T' :: "(complex ^ 'd ^ 'd) set"
      using mspace.subspace_dim_equal[OF that(2,3,1)] by auto
    have "choi_rank \<Psi> = choi_rank (\<lambda>X. \<Psi> X + \<Theta> X) \<longleftrightarrow> operator_system A = mspace.span (range C)"
      "choi_rank \<Theta> = choi_rank (\<lambda>X. \<Psi> X + \<Theta> X) \<longleftrightarrow> operator_system B = mspace.span (range C)"
      unfolding s unfolding P T choi_rank_kraus operator_system_def[symmetric]
      by (intro d sub subspace_operator_system mspace.subspace_span)+
    moreover have "operator_system A = mspace.span (range C)" if "operator_system A = operator_system B"
    proof
      have "range (products A) \<subseteq> operator_system A" "range (products B) \<subseteq> operator_system B"
        unfolding operator_system_def by (rule mspace.span_superset)+
      hence "range C \<subseteq> operator_system A" unfolding rC that by (rule Un_least)
      thus "mspace.span (range C) \<subseteq> operator_system A" by (rule mspace.span_minimal[OF _ subspace_operator_system])
    qed (rule sub)
    ultimately show ?thesis by metis
  qed
  show "?S \<longleftrightarrow> {X. complement_map A X = 0} = {X. complement_map B X = 0}"
    unfolding complement_kernel perp_eq_iff[OF subspace_operator_system subspace_operator_system] ..
  show "?S \<longleftrightarrow> (\<forall>X Y :: complex ^ 'd ^ 'd. ampliated_output A X ** ampliated_output A Y = 0 \<longleftrightarrow> ampliated_output B X ** ampliated_output B Y = 0)"
    unfolding orthogonal_outputs
  proof
    assume h: "\<forall>X Y :: complex ^ 'd ^ 'd. Y ** adj X \<in> perp (operator_system A) \<longleftrightarrow> Y ** adj X \<in> perp (operator_system B)"
    have one: "Y ** adj (mat 1) = Y" for Y :: "complex ^ 'd ^ 'd"
    proof -
      have "adj (mat 1) = (mat 1 :: complex ^ 'd ^ 'd)" by (simp add: adj_def mat_def vec_eq_iff)
      thus ?thesis by simp
    qed
    have "perp (operator_system A) = perp (operator_system B)" using h[rule_format, of _ "mat 1"] unfolding one by blast
    thus ?S unfolding perp_eq_iff[OF subspace_operator_system subspace_operator_system] .
  qed simp
qed

end
