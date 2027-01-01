theory Late_First_Difference
  imports Three_Paths
begin

section \<open>The two relations agree for $(r+2)l-1$ steps and differ in the next step\<close>

subsection \<open>Explicit orbits\<close>

lemma relpowp_join: "(E ^^ j) x y \<Longrightarrow> (E ^^ k) y z \<Longrightarrow> (E ^^ (j + k)) x z"
  by (auto simp: relpowp_add)

lemma relpowp_cycle: "(E ^^ n) x x \<Longrightarrow> (E ^^ (j * n)) x x"
  by (induction j) (auto simp: relpowp_add)

lemma relpowp_path:
  assumes "\<And>i. i < j \<Longrightarrow> E (f i) (f (Suc i))"
  shows "(E ^^ j) (f 0) (f j)"
  using assms by (induction j) (auto simp: relpowp_last)

lemma orbits:
  assumes r: "1 \<le> r" and l: "2 \<le> l"
  shows "i < l \<Longrightarrow> s = PA 0 \<or> (\<exists>t<r. s = PU t) \<Longrightarrow> (arrows r l f ^^ (l - i)) (PA i) s"
    and "s = PB 0 \<or> s = PU 0 \<or> s = PC 0 \<Longrightarrow> (arrows r l f ^^ (l - 1)) (PB 0) s"
    and "s = PB 0 \<or> s = PA 0 \<Longrightarrow> (arrows r l f ^^ (l + r)) (PC 0) s"
    and "1 \<le> e \<Longrightarrow> e \<le> r \<Longrightarrow> (arrows r l f ^^ e) (PU 0) (PA 0)"
proof -
  let ?E = "arrows r l f"
  {
    assume i: "i < l" and s: "s = PA 0 \<or> (\<exists>t<r. s = PU t)"
    have "(?E ^^ (l - 1 - i)) (PA (i + 0)) (PA (i + (l - 1 - i)))" by (rule relpowp_path) simp
    moreover have "i + (l - 1 - i) = l - 1" using i by simp
    moreover have "?E (PA (l - 1)) s" using l s by auto
    ultimately have p: "(?E ^^ Suc (l - 1 - i)) (PA i) s" unfolding relpowp_last by auto
    have n: "l - i = Suc (l - 1 - i)" using i by simp
    show "(?E ^^ (l - i)) (PA i) s" unfolding n by (rule p)
  }
  {
    assume s: "s = PB 0 \<or> s = PU 0 \<or> s = PC 0"
    have "(?E ^^ (l - 2)) (PB 0) (PB (l - 2))" by (rule relpowp_path) auto
    moreover have "?E (PB (l - 2)) s" using l s by auto
    ultimately have p: "(?E ^^ Suc (l - 2)) (PB 0) s" unfolding relpowp_last by blast
    have n: "l - 1 = Suc (l - 2)" using l by simp
    show "(?E ^^ (l - 1)) (PB 0) s" unfolding n by (rule p)
  }
  {
    assume s: "s = PB 0 \<or> s = PA 0"
    have "(?E ^^ (l + r - 1)) (PC 0) (PC (l + r - 1))" by (rule relpowp_path) auto
    moreover have "?E (PC (l + r - 1)) s" using l s by auto
    ultimately have p: "(?E ^^ Suc (l + r - 1)) (PC 0) s" unfolding relpowp_last by blast
    have n: "Suc (l + r - 1) = l + r" using l by simp
    show "(?E ^^ (l + r)) (PC 0) s" by (rule p[unfolded n])
  }
  {
    assume e: "1 \<le> e" "e \<le> r"
    have "(?E ^^ (e - 1)) (PU 0) (PU (e - 1))" by (rule relpowp_path) (use e in auto)
    moreover have "?E (PU (e - 1)) (PA 0)" by simp
    ultimately have p: "(?E ^^ Suc (e - 1)) (PU 0) (PA 0)" unfolding relpowp_last by blast
    have n: "Suc (e - 1) = e" using e by simp
    show "(?E ^^ e) (PU 0) (PA 0)" by (rule p[unfolded n])
  }
qed

subsection \<open>What the outputs of $A'$ cover\<close>

lemma outputs_cover:
  assumes r: "1 \<le> r" and l: "2 \<le> l"
  shows "e \<le> r * (m + 1) \<Longrightarrow> \<exists>u. outputs_A r u \<and> reach r l (m * l + e) u (PA 0)"
proof (induction m arbitrary: e)
  case 0
  show ?case
  proof (cases "e = 0")
    case True thus ?thesis by (intro exI[of _ "PA 0"]) (simp add: outputs_A_def)
  next
    case False
    hence "reach r l e (PU 0) (PA 0)" using 0 by (intro orbits(4)[OF r l]) simp_all
    thus ?thesis using r by (intro exI[of _ "PU 0"]) (auto simp: outputs_A_def)
  qed
next
  case (Suc m)
  define e' where "e' = min e (r * (m + 1))"
  obtain u where u: "outputs_A r u" "reach r l (m * l + e') u (PA 0)" using Suc.IH[of e'] by (auto simp: e'_def)
  have A: "reach r l (l - 0) (PA 0) (PA 0)" "reach r l (l - 0) (PA 0) (PU 0)" using r l by (intro orbits(1)[OF r l]; auto)+
  show ?case
  proof (cases "e = e'")
    case True
    have n: "Suc m * l + e = (m * l + e') + (l - 0)" using True by simp
    show ?thesis unfolding n using u(1) relpowp_join[OF u(2) A(1)] by blast
  next
    case False
    hence e: "e' = r * (m + 1)" "e' < e" by (auto simp: e'_def min_def split: if_splits)
    have "r * (Suc m + 1) = r * (m + 1) + r" by (simp add: algebra_simps)
    hence "e - e' \<le> r" using Suc(2) e by linarith
    hence "reach r l (e - e') (PU 0) (PA 0)" using e(2) by (intro orbits(4)[OF r l]) simp_all
    from relpowp_join[OF relpowp_join[OF u(2) A(2)] this]
    have p: "reach r l ((m * l + e') + (l - 0) + (e - e')) u (PA 0)" .
    have n: "Suc m * l + e = (m * l + e') + (l - 0) + (e - e')" using e(2) by simp
    show ?thesis unfolding n using u(1) p by blast
  qed
qed

lemma outputs_cover_both:
  assumes r: "1 \<le> r" and l: "2 \<le> l" and e: "e \<le> r * m"
  shows "\<exists>u. outputs_A r u \<and> reach r l (m * l + e) u (PA 0)" "\<exists>u. outputs_A r u \<and> reach r l (m * l + e) u (PU 0)"
proof -
  show "\<exists>u. outputs_A r u \<and> reach r l (m * l + e) u (PA 0)" using e by (intro outputs_cover[OF r l]) simp
  show "\<exists>u. outputs_A r u \<and> reach r l (m * l + e) u (PU 0)"
  proof (cases m)
    case 0 thus ?thesis using e r by (intro exI[of _ "PU 0"]) (auto simp: outputs_A_def)
  next
    case (Suc n)
    obtain u where u: "outputs_A r u" "reach r l (n * l + e) u (PA 0)" using outputs_cover[OF r l, of e n] e Suc by auto
    have "reach r l (l - 0) (PA 0) (PU 0)" using r l by (intro orbits(1)[OF r l]) auto
    from relpowp_join[OF u(2) this] have p: "reach r l ((n * l + e) + (l - 0)) u (PU 0)" .
    have n: "m * l + e = (n * l + e) + (l - 0)" by (simp add: Suc)
    show ?thesis unfolding n using u(1) p by blast
  qed
qed

lemma common_output_mono:
  assumes "common_output (arrows r l f) j x y" "j \<le> k"
  shows "common_output (arrows r l f) k x y"
  using assms(2,1) by (induction k rule: dec_induct) (auto intro: common_output_step arrows_total)

lemma common_output_refl: "common_output (arrows r l f) k x x"
  by (rule common_output_mono[of r l f 0]) simp_all

lemma outputs_A_arrow: "outputs_A r u \<Longrightarrow> 1 \<le> l \<Longrightarrow> arrows r l f (PA (l - 1)) u"
  by (auto simp: outputs_A_def)

lemma new_arrow_covered:
  assumes r: "1 \<le> r" and l: "2 \<le> l" and k: "k < (r + 2) * l - 1"
    and z: "z \<in> places r l" "z \<noteq> PA (l - 1)" and v: "arrows r l False z v" "common_output (arrows r l False) k (PC 0) v"
  shows "\<exists>u v'. outputs_A r u \<and> arrows r l False z v' \<and> common_output (arrows r l False) k u v'"
proof (cases "v = PC 0")
  case True
  have "\<exists>u. outputs_A r u \<and> arrows r l False z u"
  proof (cases z)
    case (PB i) thus ?thesis using v(1) r unfolding True by (intro exI[of _ "PU 0"]) (auto simp: outputs_A_def split: if_splits)
  next
    case (PU t) show ?thesis unfolding PU by (intro exI[of _ "PA 0"]) (simp add: outputs_A_def)
  qed (use v(1) z True in \<open>auto split: if_splits\<close>)
  thus ?thesis using common_output_refl by blast
next
  case False
  hence "PC 0 \<noteq> v" by simp
  from first_meeting[OF v(2) this] obtain j p q w where j: "Suc j \<le> k" "reach r l j (PC 0) p" "reach r l j v q"
    "arrows r l False p w" "arrows r l False q w" "p \<noteq> q" by blast
  have w: "entry w" by (rule two_predecessors[OF j(4,5,6)])
  have "reach r l (Suc j) (PC 0) w" unfolding relpowp_last using j(2,4) by blast
  from entry_from_C[OF r l this w] j(1) k obtain m e where me: "Suc j = m * l + e" "e \<le> r * m" by auto
  have "arrows r l False q (PA 0) \<or> arrows r l False q (PU 0)" using j(5) w by (cases q) (auto simp: entry_def split: if_splits)
  hence "reach r l (Suc j) v (PA 0) \<or> reach r l (Suc j) v (PU 0)" unfolding relpowp_last using j(3) by blast
  then obtain u where "outputs_A r u" "common_output (arrows r l False) (Suc j) u v"
    using outputs_cover_both[OF r l me(2)] unfolding me(1)[symmetric] common_output_def by blast
  thus ?thesis using common_output_mono[OF _ j(1)] v(1) by blast
qed

theorem relations_agree:
  assumes r: "1 \<le> r" and l: "2 \<le> l"
  shows "k < (r + 2) * l \<Longrightarrow> x \<in> places r l \<Longrightarrow> y \<in> places r l \<Longrightarrow>
    common_output (arrows r l True) k x y \<longleftrightarrow> common_output (arrows r l False) k x y"
proof (induction k arbitrary: x y)
  case 0 show ?case by simp
next
  case (Suc k)
  let ?E = "arrows r l False" and ?F = "arrows r l True"
  have k: "k < (r + 2) * l - 1" using Suc(2) by linarith
  have IH: "common_output ?F k u v \<longleftrightarrow> common_output ?E k u v" if "u \<in> places r l" "v \<in> places r l" for u v using Suc.IH[OF _ that] Suc(2) by simp
  note cl = arrows_places[OF r l]
  have other: "?F z v \<longleftrightarrow> ?E z v" if "z \<in> places r l" "z \<noteq> PA (l - 1)" for z v using that by (cases z) auto
  have last_A: "?F (PA (l - 1)) v \<longleftrightarrow> outputs_A r v \<or> v = PC 0" for v using l by (auto simp: outputs_A_def)
  have new: "common_output ?E (Suc k) (PA (l - 1)) z" if z: "z \<in> places r l" and c: "common_output ?F (Suc k) (PA (l - 1)) z" for z
  proof (cases "z = PA (l - 1)")
    case True thus ?thesis by (simp only: common_output_refl)
  next
    case False
    obtain u v where uv: "?F (PA (l - 1)) u" "?F z v" "common_output ?F k u v" using c unfolding common_output_Suc by blast
    have Ev: "?E z v" using uv(2) other[OF z False] by simp
    have "u \<in> places r l" using cl[OF _ uv(1)] l by simp
    hence c': "common_output ?E k u v" using uv(3) IH cl[OF z uv(2)] by blast
    have "\<exists>u v'. outputs_A r u \<and> ?E z v' \<and> common_output ?E k u v'"
    proof (cases "u = PC 0")
      case True thus ?thesis using new_arrow_covered[OF r l k z False Ev] c' by simp
    next
      case False thus ?thesis using uv(1) last_A Ev c' by blast
    qed
    moreover have "1 \<le> l" using l by simp
    ultimately show ?thesis unfolding common_output_Suc using outputs_A_arrow by blast
  qed
  show ?case
  proof
    assume c: "common_output ?F (Suc k) x y"
    show "common_output ?E (Suc k) x y"
    proof (cases "x = PA (l - 1) \<or> y = PA (l - 1)")
      case True thus ?thesis using new Suc(3,4) c common_output_sym by metis
    next
      case False
      obtain u v where uv: "?F x u" "?F y v" "common_output ?F k u v" using c unfolding common_output_Suc by blast
      hence "?E x u" "?E y v" "common_output ?E k u v" using other False Suc(3,4) IH cl[OF Suc(3) uv(1)] cl[OF Suc(4) uv(2)] by blast+
      thus ?thesis unfolding common_output_Suc by blast
    qed
  next
    assume "common_output ?E (Suc k) x y"
    then obtain u v where uv: "?E x u" "?E y v" "common_output ?E k u v" unfolding common_output_Suc by blast
    hence "common_output ?F k u v" using IH cl[OF Suc(3) uv(1)] cl[OF Suc(4) uv(2)] by blast
    thus "common_output ?F (Suc k) x y" unfolding common_output_Suc using arrows_mono uv(1,2) by blast
  qed
qed

subsection \<open>The first difference\<close>

lemma never_met:
  fixes r l k :: nat
  assumes r: "1 \<le> r" and l: "(2 * r + 1) * (r + 2) \<le> l" and h: "h = r * (r + 1) + 1" and k: "1 \<le> k" "k \<le> (r + 2) * l - 1"
    and n: "k = m' * l + e'" "e' \<le> r * (m' + 1)" and m: "1 \<le> m" "m * l + 1 \<le> k + h + m" "k + h \<le> m * l + r * m"
  shows False
proof -
  have l': "2 * (r * r) + 5 * r + 2 \<le> l" using l by (simp add: algebra_simps)
  have h': "h = r * r + r + 1" using h by (simp add: algebra_simps)
  have l1: "1 \<le> l" using l' by linarith
  have m_le: "m \<le> r + 2"
  proof (rule ccontr)
    assume "\<not> m \<le> r + 2"
    then obtain n where n: "m = r + 3 + n" by (metis not_less_eq_eq add.commute le_Suc_ex numeral_3_eq_3 add_Suc_right numeral_2_eq_2)
    have "n \<le> n * l" using l1 by simp
    moreover have "m * l = (r + 2) * l + l + n * l" unfolding n by (simp add: algebra_simps)
    ultimately have "(r + 2) * l + l + 1 \<le> k + h + r + 3" using m(2) n by linarith
    thus False using k(2) l' h' r by linarith
  qed
  have "k < m * l"
  proof (cases "m = r + 2")
    case True
    have "1 \<le> (r + 2) * l" using l1 by simp
    thus ?thesis unfolding True using k(2) by linarith
  next
    case False
    hence "m \<le> r + 1" using m_le by linarith
    hence "r * m \<le> r * (r + 1)" by (rule mult_le_mono2)
    thus ?thesis using m(3) h by linarith
  qed
  hence "m' * l < m * l" using n(1) by linarith
  hence "m' + 1 \<le> m" by simp
  hence "(m' + 1) * l \<le> m * l" "r * (m' + 1) \<le> r * m" by (rule mult_le_mono1, rule mult_le_mono2)
  moreover have "(m' + 1) * l = m' * l + l" by simp
  moreover have "r * m \<le> r * (r + 2)" using m_le by (rule mult_le_mono2)
  moreover have "r * (r + 2) = r * r + 2 * r" by (simp add: algebra_simps)
  ultimately have "l \<le> r * r + 2 * r + h + r + 1" using n m(2) m_le by linarith
  thus False using l' h' r by linarith
qed

theorem relations_differ:
  assumes r: "1 \<le> r" and l: "(2 * r + 1) * (r + 2) \<le> l"
  shows "\<exists>x\<in>places r l. \<exists>y\<in>places r l. common_output (arrows r l True) ((r + 2) * l) x y \<and> \<not> common_output (arrows r l False) ((r + 2) * l) x y"
proof -
  define h where "h = r * (r + 1) + 1"
  have l': "2 * (r * r) + 5 * r + 2 \<le> l" using l by (simp add: algebra_simps)
  have h': "h = r * r + r + 1" by (simp add: h_def algebra_simps)
  have l2: "2 \<le> l" and hl: "h < l" using l' h' by linarith+
  have h1: "1 \<le> h" by (simp add: h_def)
  let ?E = "arrows r l False" and ?F = "arrows r l True"
  obtain T where T: "(r + 2) * l = Suc T" using l2 by (cases "(r + 2) * l") auto
  have T1: "T = (r + 2) * l - 1" using T by simp
  have z: "arrows r l f (PA (h - 1)) v \<longleftrightarrow> v = PA h" for f v using hl h1 by simp
  have "common_output ?F (Suc T) (PA (l - 1)) (PA (h - 1))"
  proof -
    have "(?F ^^ ((l + r) + r * (l - 1) + (l - 1))) (PC 0) (PU 0)"
      by (rule relpowp_join[OF relpowp_join[OF orbits(3)[OF r l2] relpowp_cycle[OF orbits(2)[OF r l2]]] orbits(2)[OF r l2]]) simp_all
    moreover have "(l + r) + r * (l - 1) + (l - 1) = T" unfolding T1 using l2 by (cases l) (simp_all add: algebra_simps)
    ultimately have c: "(?F ^^ T) (PC 0) (PU 0)" by simp
    have "(?F ^^ (r + (l - 0))) (PU 0) (PU 0)"
      by (rule relpowp_join[OF orbits(4)[OF r l2 r order_refl] orbits(1)[OF r l2]]) (use r l2 in auto)
    hence "(?F ^^ ((l - h) + (r + 1) * (r + (l - 0)))) (PA h) (PU 0)"
      by (intro relpowp_join[OF orbits(1)[OF r l2 hl] relpowp_cycle]) (use r in auto)
    moreover have "(l - h) + (r + 1) * (r + (l - 0)) = T"
    proof -
      obtain j where j: "l = h + j" using hl le_Suc_ex less_imp_le by blast
      show ?thesis unfolding T1 j h' by (simp add: algebra_simps)
    qed
    ultimately have "(?F ^^ T) (PA h) (PU 0)" by simp
    hence "common_output ?F T (PC 0) (PA h)" unfolding common_output_def using c by blast
    moreover have "?F (PA (l - 1)) (PC 0)" using l2 by simp
    ultimately show ?thesis unfolding common_output_Suc z by blast
  qed
  moreover have "\<not> common_output ?E (Suc T) (PA (l - 1)) (PA (h - 1))"
  proof
    assume "common_output ?E (Suc T) (PA (l - 1)) (PA (h - 1))"
    then obtain u where u: "?E (PA (l - 1)) u" "common_output ?E T u (PA h)" unfolding common_output_Suc z by blast
    have uN: "outputs_A r u" using u(1) l2 by (simp add: outputs_A_def)
    have "u \<noteq> PA h" using uN h1 by (auto simp: outputs_A_def)
    from first_meeting[OF u(2) this] obtain j p q w where j: "Suc j \<le> T" "reach r l j u p" "reach r l j (PA h) q" "?E p w" "?E q w" "p \<noteq> q" by blast
    have w: "entry w" by (rule two_predecessors[OF j(4,5,6)])
    have "reach r l (Suc j) u w" "reach r l (Suc j) (PA h) w" unfolding relpowp_last using j by blast+
    from entry_from_outputs_A[OF r l2 uN this(1) w j(1)[unfolded T1]] entry_from_A[OF r l2 h1 hl this(2) w]
    obtain m' e' m where "Suc j = m' * l + e'" "e' \<le> r * (m' + 1)" "1 \<le> m" "m * l + 1 \<le> Suc j + h + m" "Suc j + h \<le> m * l + r * m" by blast
    from never_met[OF r l h_def _ j(1)[unfolded T1] this] show False by simp
  qed
  moreover have "PA (l - 1) \<in> places r l" "PA (h - 1) \<in> places r l" using l2 hl by simp_all
  ultimately show ?thesis unfolding T by blast
qed

end
