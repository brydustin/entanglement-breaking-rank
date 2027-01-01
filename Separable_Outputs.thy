theory Separable_Outputs
  imports Positive_Matrices Dimension_Four_Powers Rank_Bounds
begin

section \<open>Entanglement breaking maps and Kraus operators of rank one\<close>

text \<open>A positive matrix on $\mathbb C^n\otimes\mathbb C^d$ is separable if it is a finite sum of matrices $P\otimes Q$ with $P,Q\ge0$.
A linear map $\Phi$ on $M_d$ is entanglement breaking if $(\mathrm{id}\otimes\Phi)(M)$ is separable for every $M\ge0$.  The definition uses
$n=d$.  The theorem \<open>separable_for_every_ancilla\<close> gives the same property for every $n$.\<close>

definition tensor_matrix :: "complex ^ 'n::finite ^ 'n \<Rightarrow> complex ^ 'd::finite ^ 'd \<Rightarrow> complex ^ ('n \<times> 'd) ^ ('n \<times> 'd)" where
  "tensor_matrix P Q = (\<chi> p q. P $ fst p $ fst q * Q $ snd p $ snd q)"

definition separable :: "complex ^ ('n::finite \<times> 'd::finite) ^ ('n \<times> 'd) \<Rightarrow> bool" where
  "separable M \<longleftrightarrow> (\<exists>PQ :: ((complex ^ 'n ^ 'n) \<times> (complex ^ 'd ^ 'd)) list.
     (\<forall>(P, Q)\<in>set PQ. positive_matrix P \<and> positive_matrix Q) \<and> M = (\<Sum>(P, Q)\<leftarrow>PQ. tensor_matrix P Q))"

definition ancilla_map :: "(complex ^ 'd::finite ^ 'd \<Rightarrow> complex ^ 'd ^ 'd) \<Rightarrow> complex ^ ('n::finite \<times> 'd) ^ ('n \<times> 'd) \<Rightarrow> complex ^ ('n \<times> 'd) ^ ('n \<times> 'd)" where
  "ancilla_map \<Phi> M = (\<chi> p q. \<Phi> (\<chi> j l. M $ (fst p, j) $ (fst q, l)) $ snd p $ snd q)"

definition entanglement_breaking :: "(complex ^ 'd::finite ^ 'd \<Rightarrow> complex ^ 'd ^ 'd) \<Rightarrow> bool" where
  "entanglement_breaking \<Phi> \<longleftrightarrow> (\<forall>X Y. \<Phi> (X + Y) = \<Phi> X + \<Phi> Y) \<and> (\<forall>c X. \<Phi> (mscale c X) = mscale c (\<Phi> X)) \<and>
     (\<forall>M :: complex ^ ('d \<times> 'd) ^ ('d \<times> 'd). positive_matrix M \<longrightarrow> separable (ancilla_map \<Phi> M))"

subsection \<open>Kraus operators of rank one give separable outputs\<close>

lemma positive_outer: "positive_matrix (outer u u)"
proof -
  have "cinner v (outer u u *v v) = of_real ((cmod (cinner u v))\<^sup>2)" for v
  proof -
    have "cinner v (cinner u v *s u) = cinner u v * cinner v u" unfolding cinner_def sum_distrib_left by (intro sum.cong refl) (simp add: mult_ac)
    thus ?thesis unfolding cinner_outer complex_norm_square cinner_commute[of v u] .
  qed
  thus ?thesis unfolding positive_matrix_def adj_outer by simp
qed

lemma separable_zero: "separable 0"
  unfolding separable_def by (rule exI[of _ "[]"]) simp

lemma separable_add: "separable M \<Longrightarrow> separable N \<Longrightarrow> separable (M + N)"
proof -
  assume "separable M" "separable N"
  then obtain A B where "\<forall>(P, Q)\<in>set A. positive_matrix P \<and> positive_matrix Q" "M = (\<Sum>(P, Q)\<leftarrow>A. tensor_matrix P Q)"
    "\<forall>(P, Q)\<in>set B. positive_matrix P \<and> positive_matrix Q" "N = (\<Sum>(P, Q)\<leftarrow>B. tensor_matrix P Q)" unfolding separable_def by blast
  thus ?thesis unfolding separable_def by (intro exI[of _ "A @ B"]) auto
qed

lemma separable_sum: "finite I \<Longrightarrow> (\<And>i. i \<in> I \<Longrightarrow> separable (F i)) \<Longrightarrow> separable (\<Sum>i\<in>I. F i)"
  by (induction I rule: finite_induct) (simp_all add: separable_zero separable_add)

lemma separable_tensor: "separable (tensor_matrix (outer u u) (outer x x))"
  unfolding separable_def by (rule exI[of _ "[(outer u u, outer x x)]"]) (simp add: positive_outer)

lemma outer_sandwich: "(outer x y ** X ** adj (outer x y)) $ i $ k = x $ i * cnj (x $ k) * (\<Sum>j\<in>UNIV. \<Sum>l\<in>UNIV. cnj (y $ j) * X $ j $ l * y $ l)"
  for X :: "complex ^ 'd::finite ^ 'd"
proof -
  have "(outer x y ** X ** adj (outer x y)) $ i $ k = (\<Sum>l\<in>UNIV. \<Sum>j\<in>UNIV. x $ i * cnj (x $ k) * (cnj (y $ j) * X $ j $ l * y $ l))"
    unfolding adj_outer by (simp add: matrix_matrix_mult_def outer_def sum_distrib_left sum_distrib_right mult_ac)
  thus ?thesis unfolding sum_distrib_left by (subst sum.swap)
qed

lemma separable_one_term:
  fixes M :: "complex ^ ('n::finite \<times> 'd::finite) ^ ('n \<times> 'd)"
  assumes M: "positive_matrix M"
  shows "separable (ancilla_map (\<lambda>X. outer x y ** X ** adj (outer x y)) M)"
proof -
  obtain B :: "complex ^ ('n \<times> 'd) ^ ('n \<times> 'd)" where B: "M = adj B ** B" using positive_factorization[OF M] by blast
  define u :: "'n \<times> 'd \<Rightarrow> complex ^ 'n" where "u r = (\<chi> a. cnj (\<Sum>j\<in>UNIV. y $ j * B $ r $ (a, j)))" for r
  have "ancilla_map (\<lambda>X. outer x y ** X ** adj (outer x y)) M $ p $ q = (\<Sum>r\<in>UNIV. tensor_matrix (outer (u r) (u r)) (outer x x)) $ p $ q" for p q
  proof -
    have "(\<Sum>j\<in>UNIV. \<Sum>l\<in>UNIV. cnj (y $ j) * M $ (fst p, j) $ (fst q, l) * y $ l)
        = (\<Sum>j\<in>UNIV. \<Sum>l\<in>UNIV. \<Sum>r\<in>UNIV. cnj (y $ j * B $ r $ (fst p, j)) * (y $ l * B $ r $ (fst q, l)))"
      unfolding B by (simp add: matrix_matrix_mult_def adj_def sum_distrib_left sum_distrib_right mult_ac)
    also have "\<dots> = (\<Sum>r\<in>UNIV. \<Sum>j\<in>UNIV. \<Sum>l\<in>UNIV. cnj (y $ j * B $ r $ (fst p, j)) * (y $ l * B $ r $ (fst q, l)))"
      by (rule sum_rotate[symmetric])
    also have "\<dots> = (\<Sum>r\<in>UNIV. u r $ fst p * cnj (u r $ fst q))" by (simp add: u_def sum_product)
    finally show ?thesis unfolding ancilla_map_def vec_lambda_beta outer_sandwich
      by (simp add: tensor_matrix_def outer_def sum_distrib_left mult_ac)
  qed
  hence "ancilla_map (\<lambda>X. outer x y ** X ** adj (outer x y)) M = (\<Sum>r\<in>UNIV. tensor_matrix (outer (u r) (u r)) (outer x x))" unfolding vec_eq_iff by blast
  thus ?thesis by (simp only:) (intro separable_sum separable_tensor finite)
qed

lemma separable_from_kraus:
  fixes M :: "complex ^ ('n::finite \<times> 'd::finite) ^ ('n \<times> 'd)"
  assumes K: "rank_one_kraus \<Phi> Rs" and M: "positive_matrix M"
  shows "separable (ancilla_map \<Phi> M)"
proof -
  have "\<forall>R\<in>set Rs. \<exists>x y. R = outer x y \<Longrightarrow> separable (ancilla_map (\<lambda>X. \<Sum>R\<leftarrow>Rs. R ** X ** adj R) M)" for Rs :: "(complex ^ 'd ^ 'd) list"
  proof (induction Rs)
    case Nil
    have "ancilla_map (\<lambda>X. \<Sum>R\<leftarrow>[]. R ** X ** adj R) M = 0" by (simp add: ancilla_map_def vec_eq_iff)
    thus ?case by (simp only: separable_zero)
  next
    case (Cons R Rs)
    have e: "ancilla_map (\<lambda>X. \<Sum>R\<leftarrow>R # Rs. R ** X ** adj R) M = ancilla_map (\<lambda>X. R ** X ** adj R) M + ancilla_map (\<lambda>X. \<Sum>R\<leftarrow>Rs. R ** X ** adj R) M"
      by (simp add: ancilla_map_def vec_eq_iff)
    obtain x y where "R = outer x y" using Cons.prems by auto
    thus ?case unfolding e using Cons separable_one_term[OF M] by (intro separable_add) auto
  qed
  moreover have "\<Phi> = (\<lambda>X. \<Sum>R\<leftarrow>Rs. R ** X ** adj R)" using K unfolding rank_one_kraus_def by blast
  ultimately show ?thesis using K unfolding rank_one_kraus_def by blast
qed

subsection \<open>A separable Choi matrix gives Kraus operators of rank one\<close>

lemma rank_one_kraus_add: "rank_one_kraus \<Phi> Rs \<Longrightarrow> rank_one_kraus \<Psi> Ss \<Longrightarrow> rank_one_kraus (\<lambda>X. \<Phi> X + \<Psi> X) (Rs @ Ss)"
  by (auto simp: rank_one_kraus_def)

lemma rank_one_kraus_sum:
  assumes "finite I" and "\<And>i. i \<in> I \<Longrightarrow> \<exists>Rs. rank_one_kraus (F i) Rs"
  shows "\<exists>Rs. rank_one_kraus (\<lambda>X. \<Sum>i\<in>I. F i X) Rs"
  using assms
proof (induction I rule: finite_induct)
  case empty show ?case by (rule exI[of _ "[]"]) (simp add: rank_one_kraus_def)
next
  case (insert i I)
  then obtain Rs Ss where "rank_one_kraus (F i) Rs" "rank_one_kraus (\<lambda>X. \<Sum>i\<in>I. F i X) Ss" by blast
  from rank_one_kraus_add[OF this] show ?case using insert(1,2) by auto
qed

lemma kraus_of_product:
  fixes P Q :: "complex ^ 'd::finite ^ 'd"
  assumes "positive_matrix P" "positive_matrix Q"
  shows "\<exists>Rs. rank_one_kraus (\<lambda>X. mscale (\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. X $ a $ b * P $ a $ b) Q) Rs"
proof -
  obtain B C :: "complex ^ 'd ^ 'd" where B: "P = adj B ** B" and C: "Q = adj C ** C" using assms positive_factorization by blast
  define R where "R r s = outer (\<chi> i. cnj (C $ s $ i)) (\<chi> a. B $ r $ a)" for r s
  have "(\<Sum>r\<in>UNIV. \<Sum>s\<in>UNIV. R r s ** X ** adj (R r s)) $ i $ k = mscale (\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. X $ a $ b * P $ a $ b) Q $ i $ k" for X i k
  proof -
    have "(\<Sum>r\<in>UNIV. \<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. cnj (B $ r $ a) * X $ a $ b * B $ r $ b) = (\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. \<Sum>r\<in>UNIV. cnj (B $ r $ a) * X $ a $ b * B $ r $ b)"
      by (rule sum_rotate)
    also have "\<dots> = (\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. X $ a $ b * P $ a $ b)"
      unfolding B by (simp add: matrix_matrix_mult_def adj_def sum_distrib_left mult_ac)
    finally have p: "(\<Sum>r\<in>UNIV. \<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. cnj (B $ r $ a) * X $ a $ b * B $ r $ b) = (\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. X $ a $ b * P $ a $ b)" .
    have "(\<Sum>r\<in>UNIV. \<Sum>s\<in>UNIV. R r s ** X ** adj (R r s)) $ i $ k
        = (\<Sum>r\<in>UNIV. \<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. cnj (B $ r $ a) * X $ a $ b * B $ r $ b) * (\<Sum>s\<in>UNIV. cnj (C $ s $ i) * C $ s $ k)"
      unfolding sum_matrix_entry R_def outer_sandwich sum_product by (intro sum.cong refl) (simp add: mult_ac)
    thus ?thesis unfolding p by (simp add: C matrix_matrix_mult_def adj_def)
  qed
  hence e: "(\<lambda>X. mscale (\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. X $ a $ b * P $ a $ b) Q) = (\<lambda>X. \<Sum>r\<in>UNIV. \<Sum>s\<in>UNIV. R r s ** X ** adj (R r s))"
    by (intro ext) (simp only: vec_eq_iff, blast)
  have "rank_one_kraus (\<lambda>X. R r s ** X ** adj (R r s)) [R r s]" for r s unfolding rank_one_kraus_def by (auto simp: R_def)
  thus ?thesis unfolding e by (intro rank_one_kraus_sum finite) blast
qed

lemma additive_sum: "\<Phi> 0 = 0 \<Longrightarrow> (\<And>X Y. \<Phi> (X + Y) = \<Phi> X + \<Phi> Y) \<Longrightarrow> \<Phi> (\<Sum>i\<in>I. F i) = (\<Sum>i\<in>I. \<Phi> (F i))"
  for \<Phi> :: "'a::ab_group_add \<Rightarrow> 'b::ab_group_add"
  by (induction I rule: infinite_finite_induct) simp_all

theorem entanglement_breaking_iff_rank_one_kraus: "entanglement_breaking \<Phi> \<longleftrightarrow> (\<exists>Rs. rank_one_kraus \<Phi> Rs)"
  for \<Phi> :: "complex ^ 'd::finite ^ 'd \<Rightarrow> complex ^ 'd ^ 'd"
proof
  assume "entanglement_breaking \<Phi>"
  hence add: "\<And>X Y. \<Phi> (X + Y) = \<Phi> X + \<Phi> Y" and scale: "\<And>c X. \<Phi> (mscale c X) = mscale c (\<Phi> X)"
    and sep: "\<And>M :: complex ^ ('d \<times> 'd) ^ ('d \<times> 'd). positive_matrix M \<Longrightarrow> separable (ancilla_map \<Phi> M)" unfolding entanglement_breaking_def by blast+
  define v :: "complex ^ ('d \<times> 'd)" where "v = (\<chi> p. if fst p = snd p then 1 else 0)"
  obtain PQ :: "((complex ^ 'd ^ 'd) \<times> (complex ^ 'd ^ 'd)) list" where PQ: "\<forall>(P, Q)\<in>set PQ. positive_matrix P \<and> positive_matrix Q"
    and c: "ancilla_map \<Phi> (outer v v) = (\<Sum>(P, Q)\<leftarrow>PQ. tensor_matrix P Q)" using sep[OF positive_outer[of v]] unfolding separable_def by blast
  have unit: "\<Phi> (unit_matrix (a, b)) $ i $ k = (\<Sum>(P, Q)\<leftarrow>PQ. P $ a $ b * Q $ i $ k)" for a b i k
  proof -
    have "(\<chi> j l. outer v v $ (a, j) $ (b, l)) = unit_matrix (a, b)" by (auto simp: vec_eq_iff outer_def v_def)
    hence "\<Phi> (unit_matrix (a, b)) $ i $ k = ancilla_map \<Phi> (outer v v) $ (a, i) $ (b, k)" by (simp add: ancilla_map_def)
    moreover have "(\<Sum>(P, Q)\<leftarrow>L. tensor_matrix P Q) $ (a, i) $ (b, k) = (\<Sum>(P, Q)\<leftarrow>L. P $ a $ b * Q $ i $ k)" for L :: "((complex ^ 'd ^ 'd) \<times> (complex ^ 'd ^ 'd)) list"
      by (induction L) (auto simp: tensor_matrix_def)
    ultimately show ?thesis unfolding c by simp
  qed
  have "mscale 0 0 = (0 :: complex ^ 'd ^ 'd)" "mscale 0 (\<Phi> 0) = 0" by (simp_all add: vec_eq_iff)
  hence zero: "\<Phi> 0 = 0" using scale[of 0 0] by simp
  have form: "\<Phi> X = (\<Sum>(P, Q)\<leftarrow>PQ. mscale (\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. X $ a $ b * P $ a $ b) Q)" for X
  proof -
    have l: "(\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. X $ a $ b * (\<Sum>(P, Q)\<leftarrow>L. P $ a $ b * Q $ i $ k))
        = (\<Sum>(P, Q)\<leftarrow>L. mscale (\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. X $ a $ b * P $ a $ b) Q) $ i $ k" for L :: "((complex ^ 'd ^ 'd) \<times> (complex ^ 'd ^ 'd)) list" and i k
      by (induction L) (auto simp: distrib_left sum.distrib sum_distrib_right mult.assoc)
    have "\<Phi> X = \<Phi> (\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. mscale (X $ a $ b) (unit_matrix (a, b)))" by (rule arg_cong[OF matrix_units])
    also have "\<dots> = (\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. mscale (X $ a $ b) (\<Phi> (unit_matrix (a, b))))" unfolding additive_sum[where \<Phi> = \<Phi>, OF zero add] scale ..
    finally show ?thesis unfolding vec_eq_iff l[symmetric] by (simp add: sum_matrix_entry unit)
  qed
  have "\<forall>(P, Q)\<in>set L. positive_matrix P \<and> positive_matrix Q \<Longrightarrow>
      \<exists>Rs. rank_one_kraus (\<lambda>X. \<Sum>(P, Q)\<leftarrow>L. mscale (\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. X $ a $ b * P $ a $ b) Q) Rs" for L :: "((complex ^ 'd ^ 'd) \<times> (complex ^ 'd ^ 'd)) list"
  proof (induction L)
    case Nil show ?case by (rule exI[of _ "[]"]) (simp add: rank_one_kraus_def)
  next
    case (Cons q L)
    obtain P Q where q: "q = (P, Q)" by (cases q)
    obtain Rs where "rank_one_kraus (\<lambda>X. mscale (\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. X $ a $ b * P $ a $ b) Q) Rs" using kraus_of_product[of P Q] Cons.prems q by auto
    moreover obtain Ss where "rank_one_kraus (\<lambda>X. \<Sum>(P, Q)\<leftarrow>L. mscale (\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. X $ a $ b * P $ a $ b) Q) Ss" using Cons by auto
    ultimately show ?case using rank_one_kraus_add unfolding q by fastforce
  qed
  from this[OF PQ] show "\<exists>Rs. rank_one_kraus \<Phi> Rs" unfolding form[symmetric] .
next
  assume "\<exists>Rs. rank_one_kraus \<Phi> Rs"
  then obtain Rs where K: "rank_one_kraus \<Phi> Rs" by blast
  hence f: "\<Phi> = (\<lambda>X. \<Sum>R\<leftarrow>Rs. R ** X ** adj R)" unfolding rank_one_kraus_def by blast
  have plus: "(A + B) ** C = A ** C + B ** C" for A B C :: "complex ^ 'd ^ 'd"
    by (simp add: matrix_matrix_mult_def vec_eq_iff distrib_right sum.distrib)
  have "(\<Sum>R\<leftarrow>L. R ** (X + Y) ** adj R) = (\<Sum>R\<leftarrow>L. R ** X ** adj R) + (\<Sum>R\<leftarrow>L. R ** Y ** adj R)"
    "(\<Sum>R\<leftarrow>L. R ** mscale c X ** adj R) = mscale c (\<Sum>R\<leftarrow>L. R ** X ** adj R)" for L :: "(complex ^ 'd ^ 'd) list" and X Y c
    by (induction L) (simp_all add: matrix_add_ldistrib plus mult_mscale vec_eq_iff distrib_left)
  thus "entanglement_breaking \<Phi>" unfolding entanglement_breaking_def using separable_from_kraus[OF K] unfolding f by blast
qed

theorem separable_for_every_ancilla:
  fixes M :: "complex ^ ('n::finite \<times> 'd::finite) ^ ('n \<times> 'd)"
  assumes "entanglement_breaking \<Phi>" and "positive_matrix M"
  shows "separable (ancilla_map \<Phi> M)"
  using assms separable_from_kraus unfolding entanglement_breaking_iff_rank_one_kraus by blast

subsection \<open>The maps $\Phi_t$\<close>

theorem depolarizing_entanglement_breaking_iff:
  assumes d: "CARD('d::finite) \<ge> 2"
  shows "entanglement_breaking (depolarizing_map t :: complex ^ 'd ^ 'd \<Rightarrow> _) \<longleftrightarrow> - 1 / real CARD('d) \<le> t \<and> t \<le> 1"
proof
  assume "entanglement_breaking (depolarizing_map t :: complex ^ 'd ^ 'd \<Rightarrow> _)"
  then obtain Rs :: "(complex ^ 'd ^ 'd) list" where K: "rank_one_kraus (depolarizing_map t) Rs" unfolding entanglement_breaking_iff_rank_one_kraus by blast
  note e = rank_one_kraus_entries[OF K]
  have R: "\<exists>x y. R = outer x y" if "R \<in> set Rs" for R using K that unfolding rank_one_kraus_def by blast
  have "\<exists>i j :: 'd. i \<noteq> j"
  proof (rule ccontr)
    assume "\<not> ?thesis"
    hence "(UNIV :: 'd set) \<subseteq> {undefined}" by blast
    from card_mono[OF _ this] show False using d by simp
  qed
  then obtain i j :: 'd where ij: "i \<noteq> j" by blast
  have "0 \<le> (\<Sum>R\<leftarrow>Rs. Re (R $ i $ j * cnj (R $ i $ j) + R $ j $ i * cnj (R $ j $ i) - R $ i $ i * cnj (R $ j $ j) - R $ j $ j * cnj (R $ i $ i)))"
  proof (rule sum_list_nonneg)
    fix r assume "r \<in> set (map (\<lambda>R. Re (R $ i $ j * cnj (R $ i $ j) + R $ j $ i * cnj (R $ j $ i) - R $ i $ i * cnj (R $ j $ j) - R $ j $ j * cnj (R $ i $ i))) Rs)"
    then obtain x y where r: "r = Re (outer x y $ i $ j * cnj (outer x y $ i $ j) + outer x y $ j $ i * cnj (outer x y $ j $ i) - outer x y $ i $ i * cnj (outer x y $ j $ j) - outer x y $ j $ j * cnj (outer x y $ i $ i))"
      using R by fastforce
    define a where "a = x $ i * y $ j - x $ j * y $ i"
    have "r = Re (a * cnj a)" unfolding r a_def outer_def by (simp add: algebra_simps)
    also have "\<dots> = (cmod a)\<^sup>2" unfolding complex_norm_square[symmetric] by simp
    finally show "0 \<le> r" by simp
  qed
  also have "\<dots> = Re ((\<Sum>R\<leftarrow>Rs. R $ i $ j * cnj (R $ i $ j)) + (\<Sum>R\<leftarrow>Rs. R $ j $ i * cnj (R $ j $ i)) - (\<Sum>R\<leftarrow>Rs. R $ i $ i * cnj (R $ j $ j)) - (\<Sum>R\<leftarrow>Rs. R $ j $ j * cnj (R $ i $ i)))"
    by (induction Rs) simp_all
  also have "\<dots> = 2 - 2 * t" unfolding e using ij by simp
  finally have up: "t \<le> 1" by simp
  have "0 \<le> (\<Sum>R\<leftarrow>Rs. Re (trace R * cnj (trace R)))"
    by (rule sum_list_nonneg) (auto simp: complex_mult_cnj)
  also have "\<dots> = Re (\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. \<Sum>R\<leftarrow>Rs. R $ a $ a * cnj (R $ b $ b))"
    by (induction Rs) (simp_all add: trace_def sum_product sum.distrib)
  also have "\<dots> = real CARD('d) * (1 + t * real CARD('d))"
  proof -
    have "(if a = b \<and> b = a then 1 else 0) = (if b = a then 1 else 0 :: complex)" for a b :: 'd by auto
    thus ?thesis unfolding e by (simp add: sum.distrib algebra_simps)
  qed
  finally have "0 \<le> 1 + t * real CARD('d)" using d by (simp add: zero_le_mult_iff)
  thus "- 1 / real CARD('d) \<le> t \<and> t \<le> 1" using up d by (simp add: field_simps)
next
  assume t: "- 1 / real CARD('d) \<le> t \<and> t \<le> 1"
  hence "- 1 \<le> t * real CARD('d)" using d by (simp add: field_simps)
  from entanglement_breaking_rank_attained[OF this] t show "entanglement_breaking (depolarizing_map t :: complex ^ 'd ^ 'd \<Rightarrow> _)"
    unfolding entanglement_breaking_iff_rank_one_kraus by blast
qed

end
