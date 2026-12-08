type Mixed of exception {code: integer, enabled: boolean, mask: bits(3)};

func main() => integer
begin
    try
        let n = -3;
        throw Mixed {code = n, enabled = FALSE, mask = '001'};
    catch
        when e: Mixed => throw e;
    end;
end;
