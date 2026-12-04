# Rodada 28 · Duas pontas marcadas e três ramos na cota de Sumner

A conjectura de Sumner pede que todo torneio com 2n − 2 vértices contenha toda árvore orientada de ordem n ≥ 2. Tratamos a família dos ramos da rodada 27. A meta era marcar uma ponta escolhida da árvore de 22 vértices em um torneio de ordem 53 e usar essa escolha para juntar um terceiro ramo. [Enunciado geral](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture) · [Rodada 27](../27/README.md)

## Passo 1 · Marcar as duas pontas na mesma cópia

Em todo torneio com **pelo menos 32 vértices**, escolha **26 marcas**. Os dois ramos de 11 vértices podem ser encaixados de modo que **as duas pontas da aresta de ligação fiquem entre as marcas**. Podemos escolher separadamente a direção dessa aresta e a orientação da folha interna de cada ramo. Isso dá, em particular, a ponta previamente escolhida no torneio de ordem 53 pedido.

Divida o torneio em dois conjuntos com pelo menos 16 vértices e 13 das marcas em cada um. Em cada conjunto, no máximo seis vértices deixam de servir de raiz para o primeiro ramo, pois quaisquer sete contêm uma raiz possível. O mesmo vale para o segundo ramo. Das 13 marcas, pelo menos uma pode ser raiz de qualquer dos dois ramos. Sejam x e y as escolhidas, uma em cada conjunto. A seta entre x e y determina onde colocar cada ramo para realizar a direção desejada. As duas cópias são disjuntas por construção. [Lema geral para dois conjuntos](Sumner_MarkedBlocks.lean) · [Aplicação aos dois ramos](Sumner_FixedPair.lean)

A versão geral é `Bridge.Blocks.both_marked`. Se A e B exigem m e q marcas em torneios de ordens pelo menos Nₐ e Nᵦ, tome k com m + q ≤ k + 1 e L ≥ max(k,Nₐ,Nᵦ). Bastam 2k marcas e ordem pelo menos 2L para colocar simultaneamente as duas pontas entre as marcas. `short_both`, `short_fixed` e `fixed_at_53` são os enunciados para os ramos de 11 vértices.

## Passo 3 · Ligar um terceiro ramo na ponta escolhida

A árvore de **33 vértices** obtida de três desses ramos aparece em **todo torneio com pelo menos 64 vértices**. As orientações das duas arestas de ligação são independentes. A escolha de qual ponta do primeiro par recebe o terceiro ramo também é livre. Cada uma das três folhas internas pode ser invertida independentemente. O teorema em Lean é `thirtythree_in_sixtyfour`.

O terceiro ramo, ligado por sua ponta ao primeiro par, também pode ter os dois comprimentos de subdivisão da rodada 26, s e r, arbitrários e independentes, com a folha na orientação original. Para n = 33 + s + r bastam 2n − 2 vértices. O par exige 26 marcas e o terceiro ramo exige 7 + s + r. A soma é n, o orçamento exato do lema de ligação da rodada 27. Além disso, pelo menos uma ponta da segunda ligação pode cair em qualquer conjunto de n − 1 marcas. [Enunciados e prova](Sumner_ThreeArms.lean)

`triple_order` verifica o número de vértices. `three_arcs` prova, para um mapa arbitrário, a equivalência entre preservar a árvore montada e preservar as arestas dos três ramos e as duas setas especificadas. A injetividade faz parte de `Copy`. O caso de 33 vértices é um resultado parcial para essa família. A otimalidade dos limiares de marcas ou de vértices do torneio permanece em aberto.

## Verificação e continuidade

O ambiente Lean 4.8.0 e Mathlib v4.8.0 da rodada 09 foi reaproveitado. O teste recompila os três módulos com avisos tratados como erros, audita 15 enunciados com `#print axioms`, verifica as dependências pelo núcleo e executa uma busca independente de cópias em torneios concretos. As únicas dependências axiomáticas encontradas foram propext, Classical.choice e Quot.sound. [Auditoria](Sumner_Audit28.lean) · [Rechecagem pelo núcleo](Sumner_Replay28.lean) · [Verificação finita](check_embeddings.py) · [Saída da execução](verification.log)

Para reproduzir a partir da raiz do repositório com o ambiente da rodada 09 preparado

```sh
cd rodadas/09
lake env bash ../28/recheck.sh
```

**Próxima questão.** Alongar o ramo central por um vértice e conservar a cota de Sumner. Ao aplicar diretamente o lema dos dois conjuntos ao par alongado, o custo passa de 26 para 28 marcas. O lema da terceira ligação admite 27. Recuperar uma marca é o primeiro caso em aberto por este método. Árvores orientadas arbitrárias ainda exigem uma escolha de corte e garantias de raiz para as peças resultantes.

Consultamos o registro do projeto até o commit 81db088, os resultados e notas do Left to Solve, os resultados de combinatória da Mathlib e a literatura sobre árvores inevitáveis em torneios. Reutilizamos `common_root`, `marked_bridge`, `arm_marks` e os lemas da Mathlib `Finset.exists_smaller_set` e `Finset.exists_intermediate_set`. A busca não identificou o mesmo critério quantitativo para marcar as duas pontas simultaneamente. A prioridade bibliográfica não foi estabelecida. Plano desta rodada no mural #1167107. [Kühn, Mycroft e Osthus](https://arxiv.org/abs/1010.4430) · [Dross e Havet](https://arxiv.org/abs/1812.05167) · [Ai e Lian](https://arxiv.org/abs/2608.11667)
