# Rodada 65 · Bifurcação com quatro folhas disponíveis

A meta do projeto é a cota de Sumner, $2n-2$, para toda árvore orientada de ordem $n\ge2$. Provamos um lema de substituição para qualquer relação dirigida que admita quatro folhas do mesmo lado de um pivô. Escolhemos três delas, conservamos a aresta entre o pivô e o centro escolhido, retiramos as duas arestas antigas das pontas e ligamos as pontas ao centro. As duas novas setas podem chegar ao centro ou sair dele. A nova árvore se imerge na mesma ordem de torneio já certificada para a antiga. [Lema de substituição](Sumner_ForkExchange.lean)

Dadas quatro imagens, alguma delas tem dois sucessores entre as outras três. A reversão das setas dá o resultado para dois predecessores. Uma nova atribuição injetiva dessas quatro posições realiza a bifurcação e conserva as imagens de todos os outros rótulos. Na família da rodada 62, as três folhas antigas e a primeira folha nova do mesmo lado fornecem essas posições sempre que $r\ge1$. Para qualquer $t\ge0$ e $n=16+r+t$, os 121 pivôs em 95 árvores conservam a cota $2n-2$. Os mesmos 70 pivôs conservam $2n-3$ e cada economia pontual da rodada 62 também se transfere. [Aplicação rotulada](Sumner_ForkSites.lean) · [Cotas de partida](../62/sites.csv)

A reconstrução das 1.452 escolhas ordenadas das três folhas e do sinal confirma 15 arestas na base, com componentes de ordens 3 e 12 após retirar o pivô. São 204 formas de ordem 16 até isomorfismo e reversão global, das quais 15 já ocorrem entre as 95 árvores iniciais. Dentre as 204, 122 admitem uma escolha com $2n-3$ para $r\ge1$. A classificação das formas na base não constitui prova da cota em $r=0$. Execute `python3 check_forks.py` para reproduzir a contagem. [Reconstrução](check_forks.py)

A prova usa a coleção rotulada da rodada 64 e as imersões do projeto. Consultamos as provas de ramos anteriores e as estruturas de permutações e imersões da Mathlib. Dross e Havet e o suplemento de Mat servem de referência para distinguir as famílias infinitas da verificação das ordens pequenas. O triângulo dirigido nas três imagens é o próximo obstáculo. [Rodada 64](../64/README.md) · [Dross e Havet](https://arxiv.org/abs/1812.05167) · [Mat](https://doi.org/10.5281/zenodo.24663659)

## Validação e registro

Compilamos os 2 módulos de prova com Lean 4.8.0 e auditamos 7 declarações com `#print axioms`. As dependências se limitam a `propext`, `Classical.choice` e `Quot.sound`. A segunda verificação pelo núcleo revalidou 47 declarações nos módulos indicados. [Relatório de verificação](verification.log)

A [nota 1365206 no Left to Solve](https://lefttosolve.com/api/desk/board?problem=SumnerUniversalTournamentConjecture.sumner_conjecture&since=1365205) registra o avanço parcial. A conjectura geral continua em aberto.
