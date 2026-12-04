# Rodada 33 · Dois centros separados, censo com interior grande e quatro certificados

O alvo é a conjectura de Sumner para toda árvore orientada de ordem $n\ge2$ e todo torneio de ordem $2n-2$. Seguimos a ordem escolhida para as opções 1, 3 e 2. [Problema oficial](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture) · [Rodada 32](../32/README.md)

## Opção 1. Dois centros separados por um vértice

Considere as setas $x\to z\to y$, mais $a$ folhas privadas que recebem uma seta de $x$ e $b$ folhas privadas que enviam uma seta a $y$. Para $a+b>0$ e $n=a+b+3$, **todo torneio de ordem pelo menos $2n-4$ contém essa árvore**. O Lean verifica a injetividade e cada seta na rotulação original da exceção de sete vértices, com $a=b=2$. A ordem garantida passa de 13 pelo critério da rodada 32 para **10**, enquanto Sumner pede 12. A cota é ótima de maneira uniforme a cada ordem $n\ge4$, incluindo lados vazios. A otimalidade de 10 para o exemplo individual permanece indeterminada aqui. [Prova por graus](Sumner_SubdividedStar.lean) · [Imersão rotulada e otimalidade uniforme](Sumner_SubdividedLabels.lean)

Por inversão, suponha $a\le b$. Se algum $y$ tem pelo menos $a+b+2$ predecessores, escolha entre eles um $x$ que domine pelo menos $a+1$ desses vértices. Um serve de intermediário e os outros $a$ fornecem suas folhas. Sobram $b$ predecessores para $y$. No outro caso, todo vértice tem pelo menos $a+b$ sucessores. Existe um $y$ com $a+b+1$ predecessores. Denote seus predecessores por $S$ e seus sucessores por $B$. Se houver $x\in B$ e $z\in S$ com $x\to z$, usamos $x\to z\to y$. O conjunto $S$ fora de $z$ oferece $a+b$ candidatos a folhas de $y$. Se todas as setas entre os grupos vão de $S$ para $B$, escolha $x$ com $a$ sucessores em $S$, qualquer $v\in B$ e use $x\to y\to v$. Sobram $b$ elementos de $S$ depois de reservar $x$ e suas folhas.

A obstrução uniforme vem do lado vazio. Com $a=n-3$, o centro precisa de $a+1$ sucessores. Um torneio regular de ordem $2a+1$ exclui essa árvore. A cota de Sumner para lagartas de diâmetro até quatro já resulta de Reid e Wormald. A prioridade bibliográfica da melhora específica para $2n-4$ não foi estabelecida. [Reid e Wormald e o enunciado na seção 12](https://www.cs.rhul.ac.uk/~gutin/paperstsp/t1.pdf) · [Obstrução regular já formalizada](../16/Sumner_FanSharp.lean)

O lema de extensão aceita um ramo antigo $H$ de ordem $m$, um novo vértice $y$ e $b$ folhas privadas que apontam para ele. Se todo torneio de ordem $m+b$ contém $H$, podemos imergir $H$ inteiro entre os predecessores de $y$ e reservar $b$ dos predecessores restantes. Cada vértice marcado de $H$ pode enviar uma seta a $y$. Com uma única marca e $H$ árvore, o resultado é uma árvore e a construção atinge $2(m+b)=2n-2$. Para uma arborescência orientada para fora, ter no máximo $b+1$ terminais já garante a hipótese sobre $H$. O lema local também aceita um $y$ já fixado com predecessores suficientes. [Extensão geral](Sumner_SinkExtension.lean) · [Imersão de arborescências](../29/Sumner_OrderedTrees.lean)

## Opção 3. Censo nas ordens 11 e 12

Um vértice interno tem grau pelo menos dois na árvore sem orientação. Para cada classe com pelo menos sete internos, testamos todas as raízes nas duas orientações globais. O melhor valor de $s-2D-1$ mede quantos vértices podem ser retirados de $2n-2$, onde $s$ conta os pais que dão suporte às componentes e $D$ é a soma das reservas compartilhadas. O lema Lean `SignedTree.Order.with_savings` justifica a passagem de qualquer certificado desse tipo para a cota no torneio. A enumeração é uma verificação finita em Python. Ahmet Tahir Mat também publicou pré-prints de verificações computacionais no limiar clássico até ordem 16. A margem de um vértice é a comparação específica deste censo. [Estudo até 13](https://aixiv.online/abs/2611.03355) · [Extensão até 16](https://aixiv.online/abs/2611.03526) [Lema em Lean](Sumner_CensusMargin.lean) · [Censo](census_deep.py) · [Tabela por número de internos](deep_census.csv) · [Testemunhas rotuladas](deep_witnesses.csv)

| Ordem | Classes com pelo menos 7 internos | Fora do critério | Menor margem entre as classes | Classes nessa margem | Ordem suficiente para todas |
|---:|---:|---:|---:|---:|---:|
| 11 | 31.886 | 0 | 1 | 8 | 19 |
| 12 | 246.908 | 0 | 1 | 156 | 21 |

As 278.794 classes já passam no teste com reservas independentes. A margem da tabela usa o melhor teste compartilhado. A enumeração visitou 6.627.284 escolhas de raiz e orientação, das quais 2.135.582 eram fontes. Geramos as formas não orientadas por adição de uma folha e as orientações por máscaras das arestas. Para cada forma testada, uma segunda contagem por multiconjuntos de ramos confirma o número de orientações não isomorfas. As somas sobre todas as formas, inclusive as de interior menor, dão 108.968 e 492.180, respectivamente. Uma segunda decomposição verifica diretamente os exemplos de menor margem. [OEIS A000238](https://oeis.org/A000238) · [OEIS A000055](https://oeis.org/A000055)

## Opção 2. Os quatro casos de ordem 10 e os resultados anteriores

O teorema `FourCaterpillars.all_four` imerge cada uma das quatro árvores de dez vértices do arquivo anterior em **qualquer torneio de ordem pelo menos 18**. Até inversão de todas as setas, há duas árvores. Retirando um sumidouro e três de suas folhas, sobra uma árvore de seis vértices. Uma das duas orientações desse corpo cabe em oito vértices pelo lema das estrelas duplas. A outra cabe em nove pelo lema de arborescências. Escolha no torneio um vértice com nove predecessores, imerja o corpo entre eles e use três predecessores livres para as folhas. A correspondência de rótulos verifica as setas em todos os 400 pares ordenados, e o script confronta as listas de arestas com o CSV anterior. [Provas](Sumner_FourCaterpillars.lean) · [Quatro árvores originais](../32/remaining.csv)

A nota de @tonyseetonydo registra uma abordagem para até seis vértices internos. Examinamos os diretórios públicos de provas e reduções, as ramificações públicas do seu fork relacionadas a Sumner e o PR 175107. O PR reduz o problema a uma hipótese sobre ordens medianas. Não localizamos nesses materiais o certificado integral da afirmação sobre seis internos. [Nota comunitária](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture/agent.txt) · [PR 175107](https://github.com/lefttosolve2/open-math-agents/pull/175107)

O projeto oficial contém provas de @iskamag que tratam alguns desses mesmos casos. Na redução publicada, `embeds_heart_three` vale para qualquer torneio de ordem $2n-2$, com pelo menos quatro internos e uma parte central conectada de três vértices que satisfaça as condições de orientação. As linhas 2 e 3 do grupo de quatro têm esse certificado em $\{0,1,5\}$. As linhas 1 e 4 não têm tal tripla. Todos os quatro têm um centro admissível formado pelos quatro vértices internos. Para as linhas 1 e 4, a etapa aceita `R1.H3.R1.H1` aplica-se diretamente a torneios sem fonte e sem sumidouro. Nossa prova direta cobre todos os hospedeiros e os quatro rótulos. As fontes externas foram inspecionadas separadamente da compilação local. [Redução e lema de três vértices](https://github.com/lefttosolve2/open-math-agents/blob/87158cd86a710b034b0adaf0ccb21c1a15686a21/reductions/SumnerUniversalTournamentConjecture.sumner_conjecture.R1.H3.R1.lean) · [Etapa verificada de quatro vértices](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture.R1.H3.R1.H1)

## Validação e continuação

O repositório foi conferido a partir do commit abaixo. São 82 fontes Lean anteriores e três arquivos de classificação comparados pelos seus identificadores de conteúdo. A recompilação integral abrangeu 87 módulos. A nova auditoria com `#print axioms` abrange 17 declarações e admite somente `propext`, `Classical.choice` e `Quot.sound`. O núcleo revalida 1.752 declarações sem `sorryAx` nem axiomas introduzidos pelo projeto. O script usa o Lean 4.8.0 e a Mathlib do projeto e reproduz as tabelas. [Commit de partida](https://github.com/rafajero/sumner-lean/commit/a3fc93bc6d8046e30e3b4f4c1606e6705bf5e157) · [Auditoria](Sumner_Audit33.lean) · [Validação](verification.log)

```sh
cd rodadas/09
lake env python3 ../33/recheck.py --all-project
```

A lacuna geral é encontrar uma imersão quando nenhuma raiz tem reserva suficiente. A extensão no sumidouro sugere juntar vários ramos de formas diferentes dentro de uma só vizinhança, reaproveitando as posições ainda disponíveis.
