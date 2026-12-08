func main() => integer
begin
    let selector = 0;
    var kept: integer = 7;
    if selector == 1 then
        kept = 99;
    end;
    let after = kept;
    return after;
end;
