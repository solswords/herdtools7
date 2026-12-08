func main() => integer
begin
    var count: integer = 0;
    for i = 0 to 2 do
        while count < 2 looplimit 3 do
            count = count + 1;
            if count == 2 then
                return i + count;
            end;
        end;
    end;
    return 99;
end;
